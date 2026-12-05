module

/- Source paper attribution (adapted work):
   Adapted from Nestor Jara, "Smoothness of class C^2 of nonautonomous linearization without
   spectral conditions", Journal of Dynamics and Differential Equations (2022),
   DOI: 10.1007/s10884-022-10207-5, arXiv:2107.06745 (v1), https://arxiv.org/abs/2107.06745.
   Copyright (c) 2021 Nestor Jara, licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5, Disclaimer of Warranties). This file is an AI-generated Lean 4
   formalization adapted from the source work; no endorsement by the original author is implied. -/

public import Papers.arxiv_2107_06745.FirstOrderSmoothnessBase
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# First-Order Smoothness: Main Theorem and Dichotomy Specializations

This module proves Theorem 4.4 (`contDiff_one_backwardConj`, `isInvertible_fderiv_backwardConj`,
`isContDiffDiffeomorph_one_backwardConj`, `isContDiffDiffeomorph_one_forwardConj`, and
`isContDiffTopologicallyEquivalentOn_one`) together with the exponential and nonuniform exponential
dichotomy analyses of Corollaries 4.5 and 4.6.

## Main declarations

- `Papers.«arxiv-2107.06745».contDiff_one_backwardConj`,
  `Papers.«arxiv-2107.06745».isInvertible_fderiv_backwardConj`,
  `Papers.«arxiv-2107.06745».isContDiffDiffeomorph_one_backwardConj`,
  `Papers.«arxiv-2107.06745».isContDiffDiffeomorph_one_forwardConj`,
  `Papers.«arxiv-2107.06745».fderiv_backwardConj_comp_fderiv_forwardConj`,
  `Papers.«arxiv-2107.06745».fderiv_forwardConj_comp_fderiv_backwardConj`,
  `Papers.«arxiv-2107.06745».isContDiffTopologicallyEquivalentWith_one_forwardConj`,
  `Papers.«arxiv-2107.06745».isContDiffTopologicallyEquivalentOn_one`:
  global `C^1` diffeomorphism property of `G(τ, ·)` and `H(τ, ·)`, inverse derivative formulas,
  and `C^1`-topological equivalence under `(c1)`–`(c5)`.
- `Papers.«arxiv-2107.06745».not_exists_uniformExpDichotomy_lt_rate`,
  `Papers.«arxiv-2107.06745».isContDiffTopologicallyEquivalentOn_one_of_expDichotomy`:
  vacuity of `M + v₀ < λ` for a uniform exponential dichotomy under the standing bound on `A`,
  together with the repaired exponential-decay specialization.
- `Papers.«arxiv-2107.06745».not_isTopologicallyEquivalentOn_of_lt_exp_decay`,
  `Papers.«arxiv-2107.06745».isContDiffTopologicallyEquivalentOn_one_of_nonuniformExpDichotomy`,
  `Papers.«arxiv-2107.06745».exists_isContDiffTopologicallyEquivalentOn_of_nonuniformExpDichotomy`:
  counterexample to `[0, ∞)`-topological equivalence when `ε₀ < ε₁` in the nonuniform exponential
  dichotomy regime, and repaired quantitative and small-Lipschitz `C^1`-topological equivalence
  theorems under `ε₁ ≤ ε₀`.

## Source correspondence

Corresponds to Section 4 (Theorem 4.4 and Corollaries 4.5–4.6, lines 485–558) of
`main.tex` (`arXiv:2107.06745v1`):
- Theorem 4.4 (`\label{225}`, lines 485–496):
  `Papers.«arxiv-2107.06745».contDiff_one_backwardConj`,
  `Papers.«arxiv-2107.06745».isInvertible_fderiv_backwardConj`,
  `Papers.«arxiv-2107.06745».isContDiffDiffeomorph_one_backwardConj`,
  `Papers.«arxiv-2107.06745».isContDiffDiffeomorph_one_forwardConj`,
  `Papers.«arxiv-2107.06745».fderiv_backwardConj_comp_fderiv_forwardConj`,
  `Papers.«arxiv-2107.06745».fderiv_forwardConj_comp_fderiv_backwardConj`,
  `Papers.«arxiv-2107.06745».isContDiffTopologicallyEquivalentWith_one_forwardConj`,
  `Papers.«arxiv-2107.06745».isContDiffTopologicallyEquivalentOn_one`.
- Corollary 4.5 (lines 498–519):
  `Papers.«arxiv-2107.06745».not_exists_uniformExpDichotomy_lt_rate`,
  `Papers.«arxiv-2107.06745».isContDiffTopologicallyEquivalentOn_one_of_expDichotomy`.
- Corollary 4.6 (`\label{228}`, lines 522–558):
  `Papers.«arxiv-2107.06745».not_isTopologicallyEquivalentOn_of_lt_exp_decay`,
  `Papers.«arxiv-2107.06745».isContDiffTopologicallyEquivalentOn_one_of_nonuniformExpDichotomy`,
  `Papers.«arxiv-2107.06745».exists_isContDiffTopologicallyEquivalentOn_of_nonuniformExpDichotomy`.

## Formalization Notes

- In Theorem 4.4 (`\label{225}`, `main.tex` lines 493–495), Plastock's global inverse theorem
  requires pointwise invertibility of `(∂G/∂η)(τ, η)` in addition to `C^1` regularity and
  coercivity (`|G(τ, η)| → ∞`). Pointwise invertibility of `(∂G/∂η)(τ, η)` is proved explicitly in
  `isInvertible_fderiv_backwardConj` via the variational uniqueness theorems from
  `FirstOrderSmoothnessBase.lean`.
- In Corollary 4.5 (`main.tex` lines 498–500), the hypotheses combine the standing bound
  `‖A(s)‖ ≤ M` (`M > 1`, `d ≥ 1`) with a uniform exponential dichotomy of rate `λ > 0` (`K(s) = K`,
  `h(s) = e^{-λ s}`) and `M + v₀ < λ` (`v₀ > 0`). Because `P(0) + Q(0) = I ≠ 0` forces `λ ≤ M`
  via `‖X(t, 0)‖ ≤ e^{M t}` and `‖X(0, t)‖ ≤ e^{M t}`, this hypothesis combination is vacuous
  (`not_exists_uniformExpDichotomy_lt_rate`). Introducing an exponential decay factor
  `v(s) = v₀ e^{-ε s}` (`ε ≥ 0`) with `M + v₀ < λ + ε` yields the non-vacuous statement
  `isContDiffTopologicallyEquivalentOn_one_of_expDichotomy`.
- In Corollary 4.6 (`\label{228}`, `main.tex` lines 533–545), the decay condition
  `ε₀ > ε₁ - λ` on `|f(s, u)| ≤ κ e^{-ε₀ s}` ensures convergence of the improper integral
  `∫_t^∞ C e^{λ(t - s) + ε₁ s} κ e^{-ε₀ s} ds = (C κ / (λ + ε₀ - ε₁)) e^{(ε₁ - ε₀) t}` for each
  fixed `t ≥ 0`, but when `ε₀ < ε₁` this upper bound grows exponentially in `t` rather than
  satisfying condition `(c2)` uniformly on `[0, ∞)`. Indeed,
  `not_isTopologicallyEquivalentOn_of_lt_exp_decay` exhibits a concrete `2`-dimensional linear
  system and smooth perturbation satisfying all standing assumptions and all hypotheses of
  Corollary 4.6 with `ε₁ - λ < ε₀ < ε₁` that are not even `C^0`-topologically equivalent on
  `[0, ∞)`. Strengthening `ε₀ > ε₁ - λ` to `ε₁ ≤ ε₀` restores uniform `(c2)` boundedness and yields
  `isContDiffTopologicallyEquivalentOn_one_of_nonuniformExpDichotomy` and
  `exists_isContDiffTopologicallyEquivalentOn_of_nonuniformExpDichotomy`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2107_06745

/-! ### 1. Global `C^1` Diffeomorphism Property of `G` and `H` and `C^1`-Topological Equivalence -/

section FirstOrderMainTheorem

/-- Under conditions `(c1)`–`(c5)` with `r = 1`, the backward conjugacy `η ↦ G(τ, η)` is of class
`C^1` on `ℝ^d` for every `τ ≥ 0`. -/
theorem contDiff_one_backwardConj {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v K h : ℝ → ℝ} {p q : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q)
    (hc4 : HasSpatialSmoothness f 1)
    (hc5 : HasIntegrableGrowthBound A K h v)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ContDiff ℝ 1 (backwardConj A P Q f τ) := by
  have hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b) := fun _ hb ↦
    integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hs ↦ hf.nonneg_u hs) hc2 hb
  have hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b) := fun _ hb ↦
    integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hs ↦ hf.nonneg_v hs) hc3.hasBoundedGreenIntegral hb
  have heq : backwardConj A P Q f τ =
      fun η ↦ transitionOp A τ 0 (quasilinearSol A f τ η 0 + auxZ A P Q f τ η 0) :=
    funext (backwardConj_eq_transitionOp_zero hA.continuousOn hc1.projectors hc2 hf hv_loc hτ)
  rw [heq]
  exact (transitionOp A τ 0).contDiff.comp
    ((contDiff_quasilinearSol_state hA.continuousOn hf hc4 hu_loc hv_loc le_rfl hτ).add
      (contDiff_one_auxZ_zero hA hf hc1 hc2 hc3 hc4 hc5 hτ))

/-- Under conditions `(c1)`–`(c5)` with `r = 1`, the spatial Fréchet derivative of `G(τ, ·)` is
invertible at every `η ∈ ℝ^d` for every `τ ≥ 0`. -/
theorem isInvertible_fderiv_backwardConj {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v K h : ℝ → ℝ} {p q : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q)
    (hc4 : HasSpatialSmoothness f 1)
    (hc5 : HasIntegrableGrowthBound A K h v)
    {τ : ℝ} (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (backwardConj A P Q f τ) η).IsInvertible := by
  have hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b) := fun _ hb ↦
    integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hs ↦ hf.nonneg_u hs) hc2 hb
  have hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b) := fun _ hb ↦
    integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hs ↦ hf.nonneg_v hs) hc3.hasBoundedGreenIntegral hb
  let L := fderiv ℝ (backwardConj A P Q f τ) η
  suffices hinj : Function.Injective L by
    let e := (LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv
    exact ⟨e, ContinuousLinearMap.ext fun _ ↦ rfl⟩
  rw [injective_iff_map_eq_zero]
  intro u₀ hu₀
  have hG_eq : backwardConj A P Q f τ =
      fun ζ ↦ transitionOp A τ 0 (quasilinearSol A f τ ζ 0 + auxZ A P Q f τ ζ 0) :=
    funext (backwardConj_eq_transitionOp_zero hA.continuousOn hc1.projectors hc2 hf hv_loc hτ)
  have hsol0_d : DifferentiableAt ℝ (fun ζ ↦ quasilinearSol A f τ ζ 0) η :=
    (contDiff_quasilinearSol_state hA.continuousOn hf hc4 hu_loc hv_loc le_rfl hτ).differentiable
      one_ne_zero η
  have haux0_d : DifferentiableAt ℝ (fun ζ ↦ auxZ A P Q f τ ζ 0) η :=
    (hasFDerivAt_auxZ_zero hA hf hc1 hc2 hc3 hc4 hc5 hτ η).2.differentiableAt
  have hL_eq : L = (transitionOp A τ 0).comp
      (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ 0) η +
        fderiv ℝ (fun ζ ↦ auxZ A P Q f τ ζ 0) η) := by
    dsimp only [L]
    rw [hG_eq]
    exact ((transitionOp A τ 0).hasFDerivAt.comp η
      (hsol0_d.hasFDerivAt.add haux0_d.hasFDerivAt)).fderiv
  have hsum_zero : fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ 0) η u₀ +
      fderiv ℝ (fun ζ ↦ auxZ A P Q f τ ζ 0) η u₀ = 0 := by
    have h1 := congrArg (transitionOp A 0 τ) hu₀
    rw [hL_eq, ContinuousLinearMap.comp_apply, map_zero,
      transitionOp_comp_symm_apply hA.continuousOn 0 τ] at h1
    exact h1
  let z : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η u₀
  let B_op : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun s ↦ fderiv ℝ (f s) (quasilinearSol A f τ η s)
  have hz_growth : ∀ s ≥ 0, ‖z s‖ ≤ ‖z 0‖ * Real.exp (∫ r in (0 : ℝ)..s, (‖A r‖ + v r)) := by
    intro s hs
    have hcomp_eq : (fun ζ ↦ quasilinearSol A f τ ζ s) =
        (fun w ↦ quasilinearSol A f 0 w s) ∘ (fun ζ ↦ quasilinearSol A f τ ζ 0) :=
      funext fun ζ ↦ (quasilinearSol_comp_of_integrable hA.continuousOn hf hv_loc hs le_rfl hτ
        ζ).symm
    have hd_outer : DifferentiableAt ℝ (fun w ↦ quasilinearSol A f 0 w s)
        (quasilinearSol A f τ η 0) :=
      (contDiff_quasilinearSol_state hA.continuousOn hf hc4 hu_loc hv_loc hs le_rfl).differentiable
        one_ne_zero _
    have hzs_eq : z s =
        fderiv ℝ (fun w ↦ quasilinearSol A f 0 w s) (quasilinearSol A f τ η 0) (z 0) := by
      dsimp only [z]
      rw [hcomp_eq, fderiv_comp η hd_outer hsol0_d, ContinuousLinearMap.comp_apply]
    have hnd := norm_fderiv_quasilinearSol_le hA.continuousOn hf hc4 hu_loc hv_loc le_rfl hs
      (quasilinearSol A f τ η 0)
    rw [min_eq_right hs, max_eq_left hs] at hnd
    rw [hzs_eq, mul_comm]
    exact ((fderiv ℝ (fun w ↦ quasilinearSol A f 0 w s) (quasilinearSol A f τ η 0)).le_opNorm
      (z 0)).trans (mul_le_mul_of_nonneg_right hnd (norm_nonneg _))
  obtain ⟨_, hz_duh, hz_cont⟩ :=
    fderiv_quasilinearSol_eq_duhamel_zero hA hf hc4 hu_loc hv_loc hτ η u₀
  have hB_cont : ContinuousOn B_op (Ici 0) := by
    have hy_c : ContinuousOn (quasilinearSol A f τ η) (Ici 0) := fun s hs ↦
      (hasDerivWithinAt_quasilinearSol hA.continuousOn hf hc4 hu_loc hv_loc hτ hs
        η).continuousWithinAt
    exact hc4.continuousOn_fderiv.comp (continuousOn_id.prodMk hy_c) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hB_norm : ∀ s ≥ 0, ‖B_op s‖ ≤ v s := fun s hs ↦ hf.norm_fderiv_le hs _
  have hz0_eq : z 0 = ∫ s in Ici 0, greenOp A P Q 0 s (B_op s (z s)) := by
    have hfd := fderiv_auxZ_zero_apply hA hf hc1 hc2 hc3 hc4 hc5 hτ η u₀
    have h0 : z 0 = -fderiv ℝ (fun ζ ↦ auxZ A P Q f τ ζ 0) η u₀ :=
      eq_neg_of_add_eq_zero_left hsum_zero
    rw [h0, hfd, neg_neg]
  have hgreen := variational_green_split hA.continuousOn (fun _ hs ↦ hf.nonneg_v hs) hc1 hc5
    hB_cont hz_cont hB_norm hz_growth hz_duh hz0_eq
  have hz0_zero : z 0 = 0 := by
    by_cases hP0 : P 0 = 0
    · exact variational_zero_of_P_zero hA.continuousOn (fun _ hs ↦ hf.nonneg_v hs) hv_loc hc1 hc5
        hB_cont hz_cont hB_norm hz_growth hz_duh hgreen hP0
    · exact variational_zero_of_P_ne_zero hA.continuousOn (fun _ hs ↦ hf.nonneg_v hs) hv_loc hc1
        hc3 hc5 hz_cont hB_norm hz_growth hgreen hP0
  have hzτ_eq : z τ = u₀ := by
    have hid : (fun ζ ↦ quasilinearSol A f τ ζ τ) = id :=
      funext fun ζ ↦ quasilinearSol_init A f τ ζ
    dsimp only [z]
    rw [hid, fderiv_id, ContinuousLinearMap.id_apply]
  have hnorm_u₀ : ‖u₀‖ ≤ 0 := by
    have h1 := hz_growth τ hτ
    rwa [hzτ_eq, hz0_zero, norm_zero, zero_mul] at h1
  exact norm_le_zero_iff.mp hnorm_u₀

/-- Under conditions `(c1)`–`(c5)` with `r = 1`, `η ↦ G(τ, η)` is a global `C^1` diffeomorphism of
`ℝ^d` for every `τ ≥ 0`. -/
theorem isContDiffDiffeomorph_one_backwardConj {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v K h : ℝ → ℝ} {p q : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q)
    (hc4 : HasSpatialSmoothness f 1)
    (hc5 : HasIntegrableGrowthBound A K h v)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    IsContDiffDiffeomorph ℝ 1 (backwardConj A P Q f τ) := by
  have hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b) := fun _ hb ↦
    integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hs ↦ hf.nonneg_v hs) hc3.hasBoundedGreenIntegral hb
  let e := (forwardConjHomeomorph hA.continuousOn hc1.projectors hc2 hc3 hf hv_loc hτ).symm
  have he_eq : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      backwardConj A P Q f τ :=
    funext (forwardConjHomeomorph_symm_apply hA.continuousOn hc1.projectors hc2 hc3 hf hv_loc hτ)
  have he_cd : ContDiff ℝ 1 e := he_eq.symm ▸
    contDiff_one_backwardConj hA hf hc1 hc2 hc3 hc4 hc5 hτ
  have he_inv : ∀ η, (fderiv ℝ e η).IsInvertible := fun η ↦ by
    rw [he_eq]
    exact isInvertible_fderiv_backwardConj hA hf hc1 hc2 hc3 hc4 hc5 hτ η
  exact he_eq ▸ e.isContDiffDiffeomorph_of_isInvertible_fderiv he_cd he_inv

/-- Under conditions `(c1)`–`(c5)` with `r = 1`, `ξ ↦ H(τ, ξ)` is a global `C^1` diffeomorphism of
`ℝ^d` for every `τ ≥ 0`. -/
theorem isContDiffDiffeomorph_one_forwardConj {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v K h : ℝ → ℝ} {p q : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q)
    (hc4 : HasSpatialSmoothness f 1)
    (hc5 : HasIntegrableGrowthBound A K h v)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    IsContDiffDiffeomorph ℝ 1 (forwardConj A P Q f τ) := by
  have hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b) := fun _ hb ↦
    integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hs ↦ hf.nonneg_v hs) hc3.hasBoundedGreenIntegral hb
  exact (isContDiffDiffeomorph_one_backwardConj hA hf hc1 hc2 hc3 hc4 hc5 hτ).symm
    (forwardConj_backwardConj hA.continuousOn hc1.projectors hc2 hc3 hf hv_loc hτ)
    (backwardConj_forwardConj hA.continuousOn hc1.projectors hc2 hc3 hf hv_loc hτ)

/-- Inverse derivative identity `(∂_η G)(τ, H(τ, ξ)) ∘ (∂_ξ H)(τ, ξ) = I` for `τ ≥ 0`. -/
theorem fderiv_backwardConj_comp_fderiv_forwardConj {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v K h : ℝ → ℝ} {p q : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q)
    (hc4 : HasSpatialSmoothness f 1)
    (hc5 : HasIntegrableGrowthBound A K h v)
    {τ : ℝ} (hτ : 0 ≤ τ) (ξ : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (backwardConj A P Q f τ) (forwardConj A P Q f τ ξ)).comp
      (fderiv ℝ (forwardConj A P Q f τ) ξ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b) := fun _ hb ↦
    integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hs ↦ hf.nonneg_v hs) hc3.hasBoundedGreenIntegral hb
  have hG_d : DifferentiableAt ℝ (backwardConj A P Q f τ) (forwardConj A P Q f τ ξ) :=
    (contDiff_one_backwardConj hA hf hc1 hc2 hc3 hc4 hc5 hτ).differentiable one_ne_zero _
  have hH_d : DifferentiableAt ℝ (forwardConj A P Q f τ) ξ :=
    (isContDiffDiffeomorph_one_forwardConj hA hf hc1 hc2 hc3 hc4 hc5
      hτ).contDiff.differentiable one_ne_zero ξ
  have hcomp : backwardConj A P Q f τ ∘ forwardConj A P Q f τ = id :=
    funext (backwardConj_forwardConj hA.continuousOn hc1.projectors hc2 hc3 hf hv_loc hτ)
  rw [← fderiv_comp ξ hG_d hH_d, hcomp, fderiv_id]

/-- Inverse derivative identity `(∂_ξ H)(τ, G(τ, η)) ∘ (∂_η G)(τ, η) = I` for `τ ≥ 0`. -/
theorem fderiv_forwardConj_comp_fderiv_backwardConj {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v K h : ℝ → ℝ} {p q : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q)
    (hc4 : HasSpatialSmoothness f 1)
    (hc5 : HasIntegrableGrowthBound A K h v)
    {τ : ℝ} (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (forwardConj A P Q f τ) (backwardConj A P Q f τ η)).comp
      (fderiv ℝ (backwardConj A P Q f τ) η) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b) := fun _ hb ↦
    integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hs ↦ hf.nonneg_v hs) hc3.hasBoundedGreenIntegral hb
  have hH_d : DifferentiableAt ℝ (forwardConj A P Q f τ) (backwardConj A P Q f τ η) :=
    (isContDiffDiffeomorph_one_forwardConj hA hf hc1 hc2 hc3 hc4 hc5
      hτ).contDiff.differentiable one_ne_zero _
  have hG_d : DifferentiableAt ℝ (backwardConj A P Q f τ) η :=
    (contDiff_one_backwardConj hA hf hc1 hc2 hc3 hc4 hc5 hτ).differentiable one_ne_zero η
  have hcomp : forwardConj A P Q f τ ∘ backwardConj A P Q f τ = id :=
    funext (forwardConj_backwardConj hA.continuousOn hc1.projectors hc2 hc3 hf hv_loc hτ)
  rw [← fderiv_comp η hH_d hG_d, hcomp, fderiv_id]

/-- Under conditions `(c1)`–`(c5)` with `r = 1`, the explicit conjugacy `forwardConj A P Q f`
witnesses `C^1`-topological equivalence of `x' = A(t) x` and `y' = A(t) y + f(t, y)` on `[0, ∞)`. -/
theorem isContDiffTopologicallyEquivalentWith_one_forwardConj {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v K h : ℝ → ℝ} {p q : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q)
    (hc4 : HasSpatialSmoothness f 1)
    (hc5 : HasIntegrableGrowthBound A K h v) :
    IsContDiffTopologicallyEquivalentWith A f 1 (forwardConj A P Q f) := by
  have hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b) := fun _ hb ↦
    integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hs ↦ hf.nonneg_v hs) hc3.hasBoundedGreenIntegral hb
  exact ⟨le_rfl,
    isTopologicallyEquivalentWith_forwardConj hA.continuousOn hc1.projectors hc2 hc3 hf hv_loc,
    fun t ht ↦ isContDiffDiffeomorph_one_forwardConj hA hf hc1 hc2 hc3 hc4 hc5 ht⟩

/-- Under standing assumptions and conditions `(c1)`–`(c5)` with `r = 1`, the linear system
`x' = A(t) x` and quasilinear system `y' = A(t) y + f(t, y)` are `C^1`-topologically equivalent on
`[0, ∞)`. -/
theorem isContDiffTopologicallyEquivalentOn_one {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v K h : ℝ → ℝ} {p q : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q)
    (hc4 : HasSpatialSmoothness f 1)
    (hc5 : HasIntegrableGrowthBound A K h v) :
    IsContDiffTopologicallyEquivalentOn A f 1 :=
  ⟨forwardConj A P Q f,
    isContDiffTopologicallyEquivalentWith_one_forwardConj hA hf hc1 hc2 hc3 hc4 hc5⟩

end FirstOrderMainTheorem

/-! ### 2. Exponential and Nonuniform Exponential Dichotomy Specializations -/

section DichotomySpecializations

private lemma integrableOn_exp_neg_mul {a c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s ↦ Real.exp (-(c * s))) (Ioi a) ∧
      ∫ s in Ioi a, Real.exp (-(c * s)) = Real.exp (-(c * a)) / c := by
  have hint := integrableOn_exp_mul_Ioi (a := -c) (by linarith) a
  have hval := integral_exp_mul_Ioi (a := -c) (by linarith) a
  have heq : (fun s ↦ Real.exp (-c * s)) = fun s ↦ Real.exp (-(c * s)) := by
    ext s; ring_nf
  rw [heq] at hint hval
  refine ⟨hint, ?_⟩
  rw [hval]
  have hc_ne : c ≠ 0 := hc.ne'
  field_simp

private lemma integrableOn_exp_mul_Icc_Ioi {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) :
    (IntegrableOn (fun s ↦ Real.exp (-(c * (t - s)))) (Icc 0 t) ∧
      ∫ s in Icc 0 t, Real.exp (-(c * (t - s))) ≤ 1 / c) ∧
    (IntegrableOn (fun s ↦ Real.exp (-(c * (s - t)))) (Ioi t) ∧
      ∫ s in Ioi t, Real.exp (-(c * (s - t))) = 1 / c) := by
  have hc_ne : c ≠ 0 := hc.ne'
  have h_left : IntegrableOn (fun s ↦ Real.exp (-(c * (t - s)))) (Icc 0 t) :=
    (Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).const_mul c).neg).continuousOn.integrableOn_Icc
  have h_left_le : ∫ s in Icc 0 t, Real.exp (-(c * (t - s))) ≤ 1 / c := by
    have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r ↦ Real.exp (-(c * (t - r))) / c)
        (Real.exp (-(c * (t - s)))) s := fun s _ ↦ by
      have hd : HasDerivAt (fun r ↦ -(c * (t - r))) c s := by
        have h1 := ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul c
        exact h1.neg.congr_deriv (by ring)
      simpa [hc_ne] using (hd.exp).div_const c
    have hint_ii : IntervalIntegrable (fun s ↦ Real.exp (-(c * (t - s)))) volume 0 t :=
      (Real.continuous_exp.comp
        ((continuous_const.sub continuous_id).const_mul c).neg).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ii
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht, hftc]
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, sub_zero]
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(c * t))]) hc.le
  obtain ⟨h_tail, h_tail_val⟩ := integrableOn_exp_neg_mul (a := t) hc
  have h_eq : (fun s ↦ Real.exp (-(c * (s - t)))) =
      fun s ↦ Real.exp (c * t) * Real.exp (-(c * s)) := by
    ext s
    rw [← Real.exp_add]
    congr 1; ring
  have h_right : IntegrableOn (fun s ↦ Real.exp (-(c * (s - t)))) (Ioi t) := by
    rw [h_eq]; exact h_tail.const_mul _
  have h_right_val : ∫ s in Ioi t, Real.exp (-(c * (s - t))) = 1 / c := by
    rw [h_eq, MeasureTheory.integral_const_mul, h_tail_val]
    have hne : Real.exp (c * t) ≠ 0 := (Real.exp_pos _).ne'
    calc Real.exp (c * t) * (Real.exp (-(c * t)) / c)
        = (Real.exp (c * t) * Real.exp (-(c * t))) / c := by ring
      _ = 1 / c := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact ⟨⟨h_left, h_left_le⟩, ⟨h_right, h_right_val⟩⟩

/-- **Corollary 4.5 vacuity witness**: under the standing uniform bound `‖A(s)‖ ≤ M` (`M > 1`,
`d ≥ 1`) of Section 2, there is no uniform exponential dichotomy
`HasNonuniformDichotomy A P Q (fun _ ↦ K₀) (fun s ↦ exp (-λ s))` with rate `λ > M` (in particular,
`M + v₀ < λ` for `v₀ > 0` cannot occur). -/
theorem not_exists_uniformExpDichotomy_lt_rate {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M K₀ lam : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hK₀ : 0 < K₀) (hlam : M < lam) :
    ¬ HasNonuniformDichotomy A P Q (fun _ ↦ K₀) (fun s ↦ Real.exp (-(lam * s))) := by
  intro hc1
  let i₀ : Fin d := ⟨0, hA.pos_dim⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hP_or_Q : P 0 e₀ ≠ 0 ∨ Q 0 e₀ ≠ 0 := by
    by_contra! hzero
    have hsum : (P 0 + Q 0) e₀ = 0 := by simp [hzero.1, hzero.2]
    rw [hc1.projectors.add_eq_id le_rfl, ContinuousLinearMap.id_apply] at hsum
    have h1 : (1 : ℝ) = 0 := by simpa [hsum] using he₀_norm.symm
    norm_num at h1
  have hexp_bound : ∀ t ≥ 0, (1 : ℝ) ≤ (‖e₀‖ * K₀) * Real.exp ((M - lam) * t) := by
    intro t ht
    rcases hP_or_Q with hP | hQ
    · have hX0t : ‖transitionOp A 0 t‖ ≤ Real.exp (M * t) := by
        refine (norm_transitionOp_le_exp_mul hA.continuousOn
          (fun r hr ↦ hA.norm_le hr) 0 t).trans ?_
        rw [zero_sub, abs_neg, abs_of_nonneg ht]
      have hXt0P : ‖(transitionOp A t 0).comp (P 0)‖ ≤ K₀ * Real.exp (-(lam * t)) := by
        simpa [Real.exp_zero, div_one] using hc1.norm_comp_P_le le_rfl ht
      have h_id : P 0 e₀ = transitionOp A 0 t ((transitionOp A t 0).comp (P 0) e₀) := by
        rw [ContinuousLinearMap.comp_apply, transitionOp_comp_symm_apply hA.continuousOn 0 t]
      have hnorm_P : ‖P 0 e₀‖ ≤ Real.exp (M * t) * (K₀ * Real.exp (-(lam * t)) * ‖P 0 e₀‖) := by
        have hP_idem : (transitionOp A t 0).comp (P 0) (P 0 e₀) =
            (transitionOp A t 0).comp (P 0) e₀ := by
          simp only [ContinuousLinearMap.comp_apply]
          congr 1
          exact DFunLike.congr_fun (hc1.projectors.idem_P le_rfl) e₀
        calc ‖P 0 e₀‖
            = ‖transitionOp A 0 t ((transitionOp A t 0).comp (P 0) (P 0 e₀))‖ := by
                rw [hP_idem, ← h_id]
          _ ≤ ‖transitionOp A 0 t‖ * ‖(transitionOp A t 0).comp (P 0) (P 0 e₀)‖ :=
                (transitionOp A 0 t).le_opNorm _
          _ ≤ Real.exp (M * t) * (K₀ * Real.exp (-(lam * t)) * ‖P 0 e₀‖) :=
                mul_le_mul hX0t
                  ((((transitionOp A t 0).comp (P 0)).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right hXt0P (norm_nonneg _)))
                  (norm_nonneg _) (Real.exp_nonneg _)
      have hpos : 0 < ‖P 0 e₀‖ := norm_pos_iff.mpr hP
      have hdiv : 1 ≤ Real.exp (M * t) * (K₀ * Real.exp (-(lam * t))) := by
        nlinarith [Real.exp_pos (M * t), Real.exp_pos (-(lam * t))]
      rw [he₀_norm, one_mul]
      calc (1 : ℝ) ≤ Real.exp (M * t) * (K₀ * Real.exp (-(lam * t))) := hdiv
        _ = K₀ * Real.exp ((M - lam) * t) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    · have hXt0 : ‖transitionOp A t 0‖ ≤ Real.exp (M * t) := by
        refine (norm_transitionOp_le_exp_mul hA.continuousOn
          (fun r hr ↦ hA.norm_le hr) t 0).trans ?_
        rw [sub_zero, abs_of_nonneg ht]
      have hX0tQ : ‖(transitionOp A 0 t).comp (Q t)‖ ≤ K₀ * Real.exp (-(lam * t)) := by
        simpa [Real.exp_zero, div_one] using hc1.norm_comp_Q_le le_rfl ht
      have hcomm : (transitionOp A 0 t).comp (Q t) = (Q 0).comp (transitionOp A 0 t) :=
        (hc1.projectors.comm_Q le_rfl ht).symm
      have hQ_idem : (Q 0) ((Q 0) e₀) = Q 0 e₀ :=
        DFunLike.congr_fun (hc1.projectors.idem_Q le_rfl) e₀
      have h_id : Q 0 e₀ = (transitionOp A 0 t).comp (Q t) (transitionOp A t 0 (Q 0 e₀)) := by
        rw [hcomm, ContinuousLinearMap.comp_apply,
          transitionOp_comp_symm_apply hA.continuousOn 0 t, hQ_idem]
      have hnorm_Q : ‖Q 0 e₀‖ ≤ K₀ * Real.exp (-(lam * t)) * (Real.exp (M * t) * ‖Q 0 e₀‖) := by
        calc ‖Q 0 e₀‖
            = ‖(transitionOp A 0 t).comp (Q t) (transitionOp A t 0 (Q 0 e₀))‖ := by rw [← h_id]
          _ ≤ ‖(transitionOp A 0 t).comp (Q t)‖ * ‖transitionOp A t 0 (Q 0 e₀)‖ :=
                ((transitionOp A 0 t).comp (Q t)).le_opNorm _
          _ ≤ (K₀ * Real.exp (-(lam * t))) * (Real.exp (M * t) * ‖Q 0 e₀‖) :=
                mul_le_mul hX0tQ
                  (((transitionOp A t 0).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right hXt0 (norm_nonneg _)))
                  (norm_nonneg _) (mul_nonneg hK₀.le (Real.exp_nonneg _))
      have hpos : 0 < ‖Q 0 e₀‖ := norm_pos_iff.mpr hQ
      have hdiv : 1 ≤ K₀ * Real.exp (-(lam * t)) * Real.exp (M * t) := by
        nlinarith [Real.exp_pos (M * t), Real.exp_pos (-(lam * t))]
      rw [he₀_norm, one_mul]
      calc (1 : ℝ) ≤ K₀ * Real.exp (-(lam * t)) * Real.exp (M * t) := hdiv
        _ = K₀ * Real.exp ((M - lam) * t) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have htend : Tendsto (fun t ↦ (‖e₀‖ * K₀) * Real.exp ((M - lam) * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t ↦ (M - lam) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul (‖e₀‖ * K₀)
  have h1_le_0 : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (eventually_atTop.mpr ⟨0, fun t ht ↦ hexp_bound t ht⟩)
  linarith

/-- **Repaired Corollary 4.5 (exponentially decaying perturbation)**: if `x' = A(t) x` admits a
uniform exponential dichotomy with constant projectors `P₀, Q₀`, constant `K₀ > 0`, and exponent
`λ > 0`, and `f` satisfies `(c4)` with `r = 1`, `‖f(s, u)‖ ≤ u₀ e^{-ε₀ s}`, and
`‖f(s, y₁) - f(s, y₂)‖ ≤ v₀ e^{-ε₁ s} ‖y₁ - y₂‖` (`u₀, v₀ ≥ 0`, `ε₀, ε₁ ≥ 0`) such that
`2 K₀ v₀ < λ` and `M + v₀ < λ + ε₁`, then `x' = A(t) x` and `y' = A(t) y + f(t, y)` are
`C^1`-topologically equivalent on `[0, ∞)`. -/
theorem isContDiffTopologicallyEquivalentOn_one_of_expDichotomy {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {P₀ Q₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M K₀ lam u₀ v₀ eps₀ eps₁ : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hK₀ : 0 < K₀) (hlam : 0 < lam)
    (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (heps₀ : 0 ≤ eps₀) (heps₁ : 0 ≤ eps₁)
    (hPQ_const : AreInvariantComplementaryProjectors A (fun _ ↦ P₀) (fun _ ↦ Q₀))
    (hP_bd : ∀ t s, 0 ≤ s → s ≤ t →
      ‖(transitionOp A t s).comp P₀‖ ≤ K₀ * Real.exp (-(lam * (t - s))))
    (hQ_bd : ∀ t s, 0 ≤ t → t ≤ s →
      ‖(transitionOp A t s).comp Q₀‖ ≤ K₀ * Real.exp (-(lam * (s - t))))
    (hf : IsBoundedLipschitzPerturbation f
      (fun s ↦ u₀ * Real.exp (-(eps₀ * s))) (fun s ↦ v₀ * Real.exp (-(eps₁ * s))))
    (hc4 : HasSpatialSmoothness f 1)
    (hq : 2 * K₀ * v₀ < lam)
    (hc5_cond : M + v₀ < lam + eps₁) :
    IsContDiffTopologicallyEquivalentOn A f 1 := by
  let K : ℝ → ℝ := fun _ ↦ K₀
  let h : ℝ → ℝ := fun s ↦ Real.exp (-(lam * s))
  let u : ℝ → ℝ := fun s ↦ u₀ * Real.exp (-(eps₀ * s))
  let v : ℝ → ℝ := fun s ↦ v₀ * Real.exp (-(eps₁ * s))
  have hc1 : HasNonuniformDichotomy A (fun _ ↦ P₀) (fun _ ↦ Q₀) K h := by
    refine ⟨hPQ_const, continuousOn_const, fun _ _ ↦ hK₀.le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((contDiff_const.mul contDiff_id).neg.exp).contDiffOn
    · intro s _ t _ hst
      exact Real.exp_le_exp.mpr (by nlinarith [hlam])
    · intro t ht
      refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith [hlam])⟩
    · simp [h]
    · have hmul : Tendsto (fun s ↦ -(lam * s)) atTop atBot := by
        simpa [neg_mul] using tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
      exact Real.tendsto_exp_atBot.comp hmul
    · intro t s hs hst
      have hdiv : h t / h s = Real.exp (-(lam * (t - s))) := by
        dsimp only [h]
        rw [← Real.exp_sub]
        congr 1; ring
      rw [hdiv]
      exact hP_bd t s hs hst
    · intro t s ht hts
      have hdiv : h s / h t = Real.exp (-(lam * (s - t))) := by
        dsimp only [h]
        rw [← Real.exp_sub]
        congr 1; ring
      rw [hdiv]
      exact hQ_bd t s ht hts
  have hgreen_bound : ∀ {c₀ eps : ℝ}, 0 ≤ c₀ → 0 ≤ eps →
      HasBoundedGreenIntegral A (fun _ ↦ P₀) (fun _ ↦ Q₀)
        (fun s ↦ c₀ * Real.exp (-(eps * s))) (2 * K₀ * c₀ / lam) := by
    intro c₀ eps hc₀ heps t ht
    obtain ⟨⟨hI_P, hL_P⟩, ⟨hI_Q, hL_Q⟩⟩ := integrableOn_exp_mul_Icc_Ioi ht hlam
    have hP_int : IntegrableOn
        (fun s ↦ ‖(transitionOp A t s).comp P₀‖ * (c₀ * Real.exp (-(eps * s)))) (Icc 0 t) := by
      refine ((hI_P.const_mul (K₀ * c₀)).mono' ?_ ?_)
      · exact (((continuous_transitionOp_snd hA.continuousOn t).continuousOn.clm_comp
          continuousOn_const).norm.mul
          (continuousOn_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id).neg).continuousOn)).aestronglyMeasurable
          measurableSet_Icc
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hnn : 0 ≤ ‖(transitionOp A t s).comp P₀‖ * (c₀ * Real.exp (-(eps * s))) :=
          mul_nonneg (norm_nonneg _) (mul_nonneg hc₀ (Real.exp_nonneg _))
        rw [Real.norm_of_nonneg hnn]
        calc ‖(transitionOp A t s).comp P₀‖ * (c₀ * Real.exp (-(eps * s)))
            ≤ (K₀ * Real.exp (-(lam * (t - s)))) * (c₀ * 1) :=
              mul_le_mul (hP_bd t s hs.1 hs.2)
                (mul_le_mul_of_nonneg_left
                  (Real.exp_le_one_iff.mpr (by nlinarith [heps, hs.1])) hc₀)
                (mul_nonneg hc₀ (Real.exp_nonneg _))
                (mul_nonneg hK₀.le (Real.exp_nonneg _))
          _ = (K₀ * c₀) * Real.exp (-(lam * (t - s))) := by ring
    have hQ_int : IntegrableOn
        (fun s ↦ ‖(transitionOp A t s).comp Q₀‖ * (c₀ * Real.exp (-(eps * s)))) (Ioi t) := by
      refine ((hI_Q.const_mul (K₀ * c₀)).mono' ?_ ?_)
      · exact (((continuous_transitionOp_snd hA.continuousOn t).continuousOn.clm_comp
          continuousOn_const).norm.mul
          (continuousOn_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id).neg).continuousOn)).aestronglyMeasurable
          measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs0 : 0 ≤ s := ht.trans hs.le
        have hnn : 0 ≤ ‖(transitionOp A t s).comp Q₀‖ * (c₀ * Real.exp (-(eps * s))) :=
          mul_nonneg (norm_nonneg _) (mul_nonneg hc₀ (Real.exp_nonneg _))
        rw [Real.norm_of_nonneg hnn]
        calc ‖(transitionOp A t s).comp Q₀‖ * (c₀ * Real.exp (-(eps * s)))
            ≤ (K₀ * Real.exp (-(lam * (s - t)))) * (c₀ * 1) :=
              mul_le_mul (hQ_bd t s ht hs.le)
                (mul_le_mul_of_nonneg_left
                  (Real.exp_le_one_iff.mpr (by nlinarith [heps, hs0])) hc₀)
                (mul_nonneg hc₀ (Real.exp_nonneg _))
                (mul_nonneg hK₀.le (Real.exp_nonneg _))
          _ = (K₀ * c₀) * Real.exp (-(lam * (s - t))) := by ring
    refine ⟨hP_int, hQ_int, ?_⟩
    have hP_sum : ∫ s in Icc 0 t,
          ‖(transitionOp A t s).comp P₀‖ * (c₀ * Real.exp (-(eps * s))) ≤
        (K₀ * c₀) * (1 / lam) := by
      calc ∫ s in Icc 0 t, ‖(transitionOp A t s).comp P₀‖ * (c₀ * Real.exp (-(eps * s)))
          ≤ ∫ s in Icc 0 t, (K₀ * c₀) * Real.exp (-(lam * (t - s))) := by
            refine setIntegral_mono_on hP_int (hI_P.const_mul _) measurableSet_Icc fun s hs ↦ ?_
            exact (mul_le_mul (hP_bd t s hs.1 hs.2)
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_one_iff.mpr (by nlinarith [heps, hs.1])) hc₀)
              (mul_nonneg hc₀ (Real.exp_nonneg _))
              (mul_nonneg hK₀.le (Real.exp_nonneg _))).trans_eq (by ring)
        _ = (K₀ * c₀) * ∫ s in Icc 0 t, Real.exp (-(lam * (t - s))) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (K₀ * c₀) * (1 / lam) :=
            mul_le_mul_of_nonneg_left hL_P (mul_nonneg hK₀.le hc₀)
    have hQ_sum : ∫ s in Ioi t,
          ‖(transitionOp A t s).comp Q₀‖ * (c₀ * Real.exp (-(eps * s))) ≤
        (K₀ * c₀) * (1 / lam) := by
      calc ∫ s in Ioi t, ‖(transitionOp A t s).comp Q₀‖ * (c₀ * Real.exp (-(eps * s)))
          ≤ ∫ s in Ioi t, (K₀ * c₀) * Real.exp (-(lam * (s - t))) := by
            refine setIntegral_mono_on hQ_int (hI_Q.const_mul _) measurableSet_Ioi fun s hs ↦ ?_
            have hs0 : 0 ≤ s := ht.trans hs.le
            exact (mul_le_mul (hQ_bd t s ht hs.le)
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_one_iff.mpr (by nlinarith [heps, hs0])) hc₀)
              (mul_nonneg hc₀ (Real.exp_nonneg _))
              (mul_nonneg hK₀.le (Real.exp_nonneg _))).trans_eq (by ring)
        _ = (K₀ * c₀) * ∫ s in Ioi t, Real.exp (-(lam * (s - t))) :=
            MeasureTheory.integral_const_mul _ _
        _ = (K₀ * c₀) * (1 / lam) := by rw [hL_Q]
    linarith [hP_sum, hQ_sum, show (K₀ * c₀) * (1 / lam) + (K₀ * c₀) * (1 / lam) =
      2 * K₀ * c₀ / lam by ring]
  have hc2 : HasBoundedGreenIntegral A (fun _ ↦ P₀) (fun _ ↦ Q₀) u (2 * K₀ * u₀ / lam) :=
    hgreen_bound hu₀ heps₀
  have hc3 : HasContractiveGreenIntegral A (fun _ ↦ P₀) (fun _ ↦ Q₀) v (2 * K₀ * v₀ / lam) :=
    ⟨(div_lt_one hlam).mpr hq, hgreen_bound hv₀ heps₁⟩
  have h_prim : ∀ {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Ici 0)) {τ : ℝ} (hτ : 0 ≤ τ),
      ContinuousOn (fun s ↦ ∫ r in τ..s, w r) (Ici τ) := by
    intro w hw_cont τ hτ s hs
    have hint : IntegrableOn w (uIcc τ (s + 1)) := by
      rw [uIcc_of_le (by linarith [show τ ≤ s from hs])]
      exact (hw_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ))).integrableOn_Icc
    have hpc := intervalIntegral.continuousOn_primitive_interval hint
    rw [uIcc_of_le (by linarith [show τ ≤ s from hs])] at hpc
    have hmem : Icc τ (s + 1) ∈ 𝓝[Ici τ] s := by
      rcases (show τ ≤ s from hs).eq_or_lt with rfl | hlt
      · exact Icc_mem_nhdsGE (by norm_num)
      · exact nhdsWithin_le_nhds (Icc_mem_nhds hlt (by linarith))
    exact (hpc s ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin hmem
  have hc5 : HasIntegrableGrowthBound A K h v := by
    intro τ hτ
    have hrate : 0 < lam + eps₁ - (M + v₀) := by linarith
    obtain ⟨h_tail, _⟩ := integrableOn_exp_neg_mul (a := τ) hrate
    let Cτ := K₀ * v₀ * Real.exp (-(M + v₀) * τ)
    have hmeas : AEStronglyMeasurable
        (fun s ↦ K s * h s * v s * Real.exp (∫ r in τ..s, (‖A r‖ + v r)))
        (volume.restrict (Ici τ)) := by
      have hv_c0 : ContinuousOn v (Ici 0) :=
        continuousOn_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg).continuousOn
      have h_cont : ContinuousOn
          (fun s ↦ K s * h s * v s * Real.exp (∫ r in τ..s, (‖A r‖ + v r))) (Ici τ) :=
        (((continuousOn_const.mul ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg).continuousOn)).mul
          (hv_c0.mono (Ici_subset_Ici.mpr hτ))).mul
          (Real.continuous_exp.comp_continuousOn
            (h_prim (hA.continuousOn.norm.add hv_c0) hτ)))
      exact h_cont.aestronglyMeasurable measurableSet_Ici
    refine ((h_tail.congr_set_ae Ioi_ae_eq_Ici.symm).const_mul Cτ).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hsτ : τ ≤ s := hs
    have hint_le : ∫ r in τ..s, (‖A r‖ + v r) ≤ (M + v₀) * (s - τ) := by
      have hint_w : IntervalIntegrable (fun r ↦ ‖A r‖ + v r) volume τ s := by
        have hc : ContinuousOn (fun r ↦ ‖A r‖ + v r) (Icc τ s) :=
          (hA.continuousOn.norm.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ))).add
            (continuousOn_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id).neg).continuousOn)
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hsτ).mpr hc.integrableOn_Icc
      have hint_c : IntervalIntegrable (fun _ : ℝ ↦ M + v₀) volume τ s :=
        intervalIntegrable_const
      calc ∫ r in τ..s, (‖A r‖ + v r)
          ≤ ∫ _ in τ..s, (M + v₀) := by
            refine intervalIntegral.integral_mono_on hsτ hint_w hint_c fun r hr ↦ ?_
            have hr0 : 0 ≤ r := hτ.trans hr.1
            have hv_le : v r ≤ v₀ := by
              dsimp only [v]
              calc v₀ * Real.exp (-(eps₁ * r)) ≤ v₀ * 1 :=
                    mul_le_mul_of_nonneg_left
                      (Real.exp_le_one_iff.mpr (by nlinarith [heps₁, hr0])) hv₀
                _ = v₀ := mul_one _
            exact add_le_add (hA.norm_le hr0) hv_le
        _ = (M + v₀) * (s - τ) := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hnn : 0 ≤ K s * h s * v s * Real.exp (∫ r in τ..s, (‖A r‖ + v r)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hK₀.le (Real.exp_nonneg _))
        (mul_nonneg hv₀ (Real.exp_nonneg _))) (Real.exp_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    calc K s * h s * v s * Real.exp (∫ r in τ..s, (‖A r‖ + v r))
        ≤ K₀ * Real.exp (-(lam * s)) * (v₀ * Real.exp (-(eps₁ * s))) *
            Real.exp ((M + v₀) * (s - τ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le)
            (mul_nonneg (mul_nonneg hK₀.le (Real.exp_nonneg _))
              (mul_nonneg hv₀ (Real.exp_nonneg _)))
      _ = Cτ * Real.exp (-((lam + eps₁ - (M + v₀)) * s)) := by
          calc K₀ * Real.exp (-(lam * s)) * (v₀ * Real.exp (-(eps₁ * s))) *
                  Real.exp ((M + v₀) * (s - τ))
              = (K₀ * v₀) * (Real.exp (-(lam * s)) * Real.exp (-(eps₁ * s)) *
                  Real.exp ((M + v₀) * (s - τ))) := by ring
            _ = (K₀ * v₀) * Real.exp (-(M + v₀) * τ + -((lam + eps₁ - (M + v₀)) * s)) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
            _ = (K₀ * v₀) * (Real.exp (-(M + v₀) * τ) *
                  Real.exp (-((lam + eps₁ - (M + v₀)) * s))) := by rw [Real.exp_add]
            _ = (K₀ * v₀ * Real.exp (-(M + v₀) * τ)) *
                  Real.exp (-((lam + eps₁ - (M + v₀)) * s)) := by ring
  exact isContDiffTopologicallyEquivalentOn_one hA hf hc1 hc2 hc3 hc4 hc5

/-- **Corollary 4.6 counterexample when `ε₀ < ε₁`**: there exist `A, P, Q, f` on `ℝ²` and constants
`M, C, λ, ε₀, ε₁, κ > 0` satisfying all hypotheses of Corollary 4.6 (`\label{228}`)—including
`M < λ`, `ε₁ - λ < ε₀`, `‖f(s, u)‖ ≤ κ e^{-ε₀ s}`, and `‖∂_u f(s, u)‖ ≤ ν e^{-ε₁ s}` for
every `ν > 0`—except `ε₁ ≤ ε₀`, yet `x' = A(t) x` and `y' = A(t) y + f(t, y)` are NOT even
`C^0`-topologically equivalent on `[0, ∞)`. -/
theorem not_isTopologicallyEquivalentOn_of_lt_exp_decay :
    ∃ (A P Q : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (M C lam eps₀ eps₁ kappa : ℝ),
      IsUniformlyBoundedNonsingular A M ∧
      0 < C ∧ 0 < lam ∧ 0 < eps₁ ∧ 0 < kappa ∧
      M < lam ∧ eps₁ - lam < eps₀ ∧ eps₀ < eps₁ ∧
      HasNonuniformDichotomy A P Q (fun s ↦ C * Real.exp (eps₁ * s))
        (fun s ↦ Real.exp (-(lam * s))) ∧
      (∀ nu > 0, IsBoundedLipschitzPerturbation f (fun s ↦ kappa * Real.exp (-(eps₀ * s)))
        (fun s ↦ nu * Real.exp (-(eps₁ * s)))) ∧
      HasSpatialSmoothness f 1 ∧
      ¬ IsTopologicallyEquivalentOn A f (Ici 0) := by
  let A : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦
    (4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let P : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let Q : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun s _ ↦ Real.exp s • e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hid_norm : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    ContinuousLinearMap.norm_id
  have hA0_norm : ‖(4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ = 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hid_norm, mul_one]
  have hA0_inv_norm : ‖Ring.inverse
      ((4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))‖ = (4 : ℝ)⁻¹ := by
    let u : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ :=
      ⟨(4 : ℝ) • ContinuousLinearMap.id ℝ _, (4 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ _,
        by ext x i; simp [smul_smul], by ext x i; simp [smul_smul]⟩
    have hinv : Ring.inverse ((4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) =
        (4 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Ring.inverse_unit u
    rw [hinv, norm_smul, Real.norm_of_nonneg (by positivity), hid_norm, mul_one]
  have hA_unif : IsUniformlyBoundedNonsingular A 4 := by
    refine ⟨by norm_num, continuousOn_const, fun _ _ ↦ ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨(4 : ℝ) • ContinuousLinearMap.id ℝ _, (4 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ _,
        by ext x i; simp [smul_smul], by ext x i; simp [smul_smul]⟩, rfl⟩
    · exact ⟨4, by rintro _ ⟨s, _, rfl⟩; simp [A, hA0_norm]⟩
    · exact ⟨(4 : ℝ)⁻¹, by rintro _ ⟨s, _, rfl⟩; simp [A, hA0_inv_norm]⟩
    · have himg1 : ((fun s ↦ ‖A s‖) '' Ici (0 : ℝ)) = {4} := by
        ext r; simp [A, hA0_norm]
      have himg2 : ((fun s ↦ ‖Ring.inverse (A s)‖) '' Ici (0 : ℝ)) = {(4 : ℝ)⁻¹} := by
        ext r; simp [A, hA0_inv_norm]
      rw [himg1, himg2, csSup_singleton, csSup_singleton]
      norm_num
  have hX_eq : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → transitionOp A t s =
      Real.exp (4 * (t - s)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    intro t s ht0 hs0
    refine ContinuousLinearMap.ext fun x ↦ ?_
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ Real.exp (4 * (τ - s)) • x
    have hγ_sol : IsLinearSolOn A (Ici 0) γ := fun τ _ ↦ by
      have hd : HasDerivAt γ ((4 * Real.exp (4 * (τ - s))) • x) τ := by
        have h1 : HasDerivAt (fun r ↦ Real.exp (4 * (r - s))) (4 * Real.exp (4 * (τ - s))) τ := by
          have hlin := ((hasDerivAt_id τ).sub_const s).const_mul (4 : ℝ)
          exact hlin.exp.congr_deriv (by simp only [id_eq, mul_one]; ring)
        exact h1.smul_const x
      refine hd.hasDerivWithinAt.congr_deriv ?_
      simp [A, γ, smul_smul, mul_comm]
    have hX_sol : IsLinearSolOn A (Ici 0) (fun τ ↦ transitionOp A τ s x) := fun τ hτ ↦ by
      simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
        (hasDerivWithinAt_transitionOp_fst hA_unif.continuousOn hτ s).clm_apply
          (hasDerivWithinAt_const τ (Ici 0) x)
    have heq := eq_linearSol_of_isLinearSolOn hA_unif.continuousOn hγ_sol hs0 (t := t) ht0
    have hγs : γ s = x := by simp [γ]
    rw [hγs] at heq
    have heq2 := eq_linearSol_of_isLinearSolOn hA_unif.continuousOn hX_sol hs0 (t := t) ht0
    rw [transitionOp_self] at heq2
    simpa [γ] using heq2.trans heq.symm
  have hc1 : HasNonuniformDichotomy A P Q (fun s ↦ 1 * Real.exp (2 * s))
      (fun s ↦ Real.exp (-(6 * s))) := by
    refine ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ ContinuousLinearMap.comp_id _, fun _ _ ↦ zero_add _,
      fun _ _ _ _ ↦ by simp [P], fun _ _ _ _ ↦ by simp [Q]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn
    · intro s _; positivity
    · exact ((contDiff_const.mul contDiff_id).neg.exp).contDiffOn
    · intro s _ t _ hst
      exact Real.exp_le_exp.mpr (by linarith)
    · intro t _
      exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
    · simp
    · have hmul : Tendsto (fun s : ℝ ↦ -(6 * s)) atTop atBot := by
        simpa [neg_mul] using tendsto_id.const_mul_atTop_of_neg (by norm_num : (-6 : ℝ) < 0)
      exact Real.tendsto_exp_atBot.comp hmul
    · intro t s _ _
      simp only [P, ContinuousLinearMap.comp_zero, norm_zero]
      positivity
    · intro t s ht hts
      have hs0 : 0 ≤ s := ht.trans hts
      have hdiv : Real.exp (-(6 * s)) / Real.exp (-(6 * t)) = Real.exp (-(6 * (s - t))) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [hdiv]
      simp only [Q, ContinuousLinearMap.comp_id, one_mul, hX_eq t s ht hs0, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, hid_norm, mul_one, ← Real.exp_add,
        Real.exp_le_exp]
      linarith
  have hf_lip : ∀ nu > 0, IsBoundedLipschitzPerturbation f
      (fun s ↦ 1 * Real.exp (-((-1 : ℝ) * s))) (fun s ↦ nu * Real.exp (-(2 * s))) := by
    intro nu hnu
    refine ⟨?_, fun s _ ↦ by positivity, fun s _ ↦ by positivity, ?_, ?_⟩
    · exact ((Real.continuous_exp.comp continuous_fst).smul continuous_const).continuousOn
    · intro s _ y₁ y₂
      simp only [f, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hnu.le (Real.exp_nonneg _)) (norm_nonneg _)
    · intro s _ y
      simp only [f, norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le, he₀_norm, mul_one,
        one_mul, neg_mul, neg_neg, le_refl]
  have hc4 : HasSpatialSmoothness f 1 := by
    refine ⟨le_rfl, fun t _ ↦ contDiff_const, ?_, ?_⟩
    · intro k hk
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl
      · have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
            iteratedFDeriv ℝ 0 (f p.1) p.2) =
            fun p ↦ (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin 2))
              (EuclideanSpace ℝ (Fin 2))).symm (f p.1 p.2) := by
          ext p m i
          simp
        rw [heq]
        exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp_continuousOn
          ((Real.continuous_exp.comp continuous_fst).smul continuous_const).continuousOn
      · have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
            iteratedFDeriv ℝ 1 (f p.1) p.2) = fun _ ↦ 0 := by
          ext p m i
          have h1 : iteratedFDeriv ℝ 1 (f p.1) p.2 =
              (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin 2))
                (EuclideanSpace ℝ (Fin 2))).symm 0 := by
            apply ContinuousMultilinearMap.ext
            intro v
            simp [f]
          rw [h1]
          simp
        rw [heq]
        exact continuousOn_const
    · intro t _
      exact ⟨0, by rintro _ ⟨u, _, rfl⟩; simp [f]⟩
  have hnot : ¬ IsTopologicallyEquivalentOn A f (Ici 0) := by
    rintro ⟨H, hsol, ⟨B, hB⟩, _⟩
    let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ H t 0
    have hy_sol : IsQuasilinearSolOn A f (Ici 0) y :=
      hsol (fun _ ↦ 0) (fun t _ ↦ by simpa [A] using hasDerivWithinAt_const t (Ici 0) 0)
    have hy_bdd : ∀ t ≥ 0, ‖y t‖ ≤ B := fun t ht ↦ by
      simpa [y] using hB ⟨(t, 0), ⟨ht, mem_univ _⟩, rfl⟩
    let phi : ℝ → ℝ := fun t ↦ y t 0
    have hphi_deriv : ∀ t ≥ 0, HasDerivWithinAt phi (4 * phi t + Real.exp t) (Ici 0) t := by
      intro t ht
      have hcomp := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt
        t (hy_sol t ht)
      refine hcomp.congr_deriv ?_
      simp [A, f, phi, e₀]
    have hpsi_deriv : ∀ t ≥ 0,
        HasDerivWithinAt (fun r ↦ Real.exp (-4 * r) * phi r - Real.exp (-3 * r) / (-3)) 0
          (Ici 0) t := by
      intro t ht
      have h1 : HasDerivWithinAt (fun r ↦ Real.exp (-4 * r)) (-4 * Real.exp (-4 * t)) (Ici 0) t :=
        ((hasDerivAt_id t).const_mul (-4 : ℝ)).exp.hasDerivWithinAt.congr_deriv (by
          simp only [id_eq, mul_one]; ring)
      have h2 : HasDerivWithinAt (fun r ↦ Real.exp (-3 * r) / (-3)) (Real.exp (-3 * t))
          (Ici 0) t := by
        have hd := ((hasDerivAt_id t).const_mul (-3 : ℝ)).exp.div_const (-3 : ℝ)
        exact hd.hasDerivWithinAt.congr_deriv (by simp only [id_eq, mul_one]; ring)
      refine ((h1.mul (hphi_deriv t ht)).sub h2).congr_deriv ?_
      calc -4 * Real.exp (-4 * t) * phi t + Real.exp (-4 * t) * (4 * phi t + Real.exp t) -
              Real.exp (-3 * t)
          = Real.exp (-4 * t) * Real.exp t - Real.exp (-3 * t) := by ring
        _ = 0 := by rw [← Real.exp_add]; ring_nf
    have hpsi_const : ∀ t ≥ 0,
        Real.exp (-4 * t) * phi t - Real.exp (-3 * t) / (-3) = phi 0 + 1 / 3 := fun t ht ↦ by
      let g : ℝ → ℝ := fun s ↦ Real.exp (-4 * s) * phi s - Real.exp (-3 * s) / (-3)
      have hcont : ContinuousOn g (Icc 0 t) := fun s hs ↦
        ((hpsi_deriv s hs.1).mono Icc_subset_Ici_self).continuousWithinAt
      have heq := constant_of_has_deriv_right_zero hcont
        (fun s hs ↦ (hpsi_deriv s hs.1).mono (Ici_subset_Ici.mpr hs.1))
      have hg0 : g 0 = phi 0 + 1 / 3 := by simp [g]
      rw [← hg0]
      exact heq t ⟨ht, le_rfl⟩
    have hphi_eq : ∀ t ≥ 0, phi t = (phi 0 + 1 / 3) * Real.exp (4 * t) - (1 / 3) * Real.exp t := by
      intro t ht
      have hc := hpsi_const t ht
      have h1 : Real.exp (-4 * t) * phi t = (phi 0 + 1 / 3) - (1 / 3) * Real.exp (-3 * t) := by
        linarith
      calc phi t = Real.exp (4 * t) * (Real.exp (-4 * t) * phi t) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ = Real.exp (4 * t) * ((phi 0 + 1 / 3) - (1 / 3) * Real.exp (-3 * t)) := by rw [h1]
        _ = (phi 0 + 1 / 3) * Real.exp (4 * t) -
              (1 / 3) * (Real.exp (4 * t) * Real.exp (-3 * t)) := by
            ring
        _ = (phi 0 + 1 / 3) * Real.exp (4 * t) - (1 / 3) * Real.exp t := by
            rw [← Real.exp_add]; congr 2; ring_nf
    have hphi_bdd : ∀ t ≥ 0, |phi t| ≤ B := fun t ht ↦ by
      have hle : |phi t| ≤ ‖y t‖ := by
        simpa [phi] using PiLp.norm_apply_le (y t) (0 : Fin 2)
      exact hle.trans (hy_bdd t ht)
    have h_abs_tend : Tendsto (fun t ↦ |phi t|) atTop atTop := by
      by_cases hc0 : phi 0 + 1 / 3 = 0
      · have hfun : ∀ t ≥ 0, |phi t| = (1 / 3) * Real.exp t := fun t ht ↦ by
          rw [hphi_eq t ht, hc0, zero_mul, zero_sub, abs_neg,
            abs_of_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)]
        refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨0, fun t ht ↦ (hfun t ht).ge⟩) ?_
        exact Real.tendsto_exp_atTop.const_mul_atTop (by norm_num)
      · have hpos : 0 < |phi 0 + 1 / 3| := abs_pos.mpr hc0
        have hlow : ∀ t ≥ 0,
            |phi 0 + 1 / 3| * Real.exp (4 * t) - (1 / 3) * Real.exp t ≤ |phi t| := fun t ht ↦ by
          rw [hphi_eq t ht]
          calc |phi 0 + 1 / 3| * Real.exp (4 * t) - (1 / 3) * Real.exp t
              = |(phi 0 + 1 / 3) * Real.exp (4 * t)| - |(1 / 3) * Real.exp t| := by
                rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
                  abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3), abs_of_pos (Real.exp_pos _)]
            _ ≤ |(phi 0 + 1 / 3) * Real.exp (4 * t) - (1 / 3) * Real.exp t| :=
                abs_sub_abs_le_abs_sub _ _
        have hfact : ∀ t ≥ 0,
            Real.exp t * (|phi 0 + 1 / 3| * Real.exp (3 * t) - 1 / 3) ≤ |phi t| := fun t ht ↦ by
          refine le_trans ?_ (hlow t ht)
          have heq : Real.exp t * (|phi 0 + 1 / 3| * Real.exp (3 * t) - 1 / 3) =
              |phi 0 + 1 / 3| * Real.exp (4 * t) - (1 / 3) * Real.exp t := by
            calc Real.exp t * (|phi 0 + 1 / 3| * Real.exp (3 * t) - 1 / 3)
                = |phi 0 + 1 / 3| * (Real.exp t * Real.exp (3 * t)) - (1 / 3) * Real.exp t := by
                  ring
              _ = _ := by rw [← Real.exp_add]; congr 2; ring_nf
          exact heq.le
        have ht_exp3 : Tendsto (fun t ↦ |phi 0 + 1 / 3| * Real.exp (3 * t) - 1 / 3) atTop atTop :=
          (Real.tendsto_exp_atTop.comp
            (tendsto_id.const_mul_atTop (by norm_num))).const_mul_atTop hpos |>.atTop_add
            tendsto_const_nhds
        refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨0, hfact⟩)
          (Real.tendsto_exp_atTop.atTop_mul_atTop₀ ht_exp3)
    obtain ⟨T, hT⟩ := (h_abs_tend.eventually (eventually_gt_atTop B)).exists_forall_of_atTop
    have hB_lt := hT (max T 0) (le_max_left T 0)
    have hB_le := hphi_bdd (max T 0) (le_max_right T 0)
    linarith
  exact ⟨A, P, Q, f, 4, 1, 6, -1, 2, 1, hA_unif, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hc1, hf_lip, hc4, hnot⟩

/-- **Repaired Corollary 4.6 (`\label{228}`, quantitative small-`ν` version)**: under a nonuniform
exponential dichotomy `K(s) = C e^{ε₁ s}`, `h(s) = e^{-λ s}` (`C, λ > 0`, `ε₁ ≥ 0`) with
`‖f(s, u)‖ ≤ κ e^{-ε₀ s}`, `‖f(s, y₁) - f(s, y₂)‖ ≤ ν e^{-ε₁ s} ‖y₁ - y₂‖`, and `(c4)` for
`r = 1`, if `ε₁ ≤ ε₀`, `2 C ν < λ`, and `M + ν < λ`, then `x' = A(t) x` and
`y' = A(t) y + f(t, y)` are `C^1`-topologically equivalent on `[0, ∞)`. -/
theorem isContDiffTopologicallyEquivalentOn_one_of_nonuniformExpDichotomy {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M C lam eps₀ eps₁ kappa nu : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hC : 0 < C) (hlam : 0 < lam)
    (heps₁ : 0 ≤ eps₁) (heps_le : eps₁ ≤ eps₀)
    (hkappa : 0 ≤ kappa) (hnu : 0 ≤ nu)
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hP_bd : ∀ t s, 0 ≤ s → s ≤ t →
      ‖(transitionOp A t s).comp (P s)‖ ≤ C * Real.exp (-(lam * (t - s)) + eps₁ * s))
    (hQ_bd : ∀ t s, 0 ≤ t → t ≤ s →
      ‖(transitionOp A t s).comp (Q s)‖ ≤ C * Real.exp (-(lam * (s - t)) + eps₁ * s))
    (hf : IsBoundedLipschitzPerturbation f
      (fun s ↦ kappa * Real.exp (-(eps₀ * s))) (fun s ↦ nu * Real.exp (-(eps₁ * s))))
    (hc4 : HasSpatialSmoothness f 1)
    (hq : 2 * C * nu < lam)
    (hc5_cond : M + nu < lam) :
    IsContDiffTopologicallyEquivalentOn A f 1 := by
  let K : ℝ → ℝ := fun s ↦ C * Real.exp (eps₁ * s)
  let h : ℝ → ℝ := fun s ↦ Real.exp (-(lam * s))
  let u : ℝ → ℝ := fun s ↦ kappa * Real.exp (-(eps₀ * s))
  let v : ℝ → ℝ := fun s ↦ nu * Real.exp (-(eps₁ * s))
  have hc1 : HasNonuniformDichotomy A P Q K h := by
    refine ⟨hPQ, (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn, fun s _ ↦ by positivity, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · exact ((contDiff_const.mul contDiff_id).neg.exp).contDiffOn
    · intro s _ t _ hst
      exact Real.exp_le_exp.mpr (by nlinarith [hlam])
    · intro t ht
      exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith [hlam])⟩
    · simp [h]
    · have hmul : Tendsto (fun s ↦ -(lam * s)) atTop atBot := by
        simpa [neg_mul] using tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
      exact Real.tendsto_exp_atBot.comp hmul
    · intro t s hs hst
      have hdiv : K s * (h t / h s) = C * Real.exp (-(lam * (t - s)) + eps₁ * s) := by
        dsimp only [K, h]
        rw [← Real.exp_sub, mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [hdiv]
      exact hP_bd t s hs hst
    · intro t s ht hts
      have hdiv : K s * (h s / h t) = C * Real.exp (-(lam * (s - t)) + eps₁ * s) := by
        dsimp only [K, h]
        rw [← Real.exp_sub, mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [hdiv]
      exact hQ_bd t s ht hts
  have hgreen_bound : ∀ {c₀ eps : ℝ}, 0 ≤ c₀ → eps₁ ≤ eps →
      HasBoundedGreenIntegral A P Q (fun s ↦ c₀ * Real.exp (-(eps * s))) (2 * C * c₀ / lam) := by
    intro c₀ eps hc₀ heps t ht
    obtain ⟨⟨hI_P, hL_P⟩, ⟨hI_Q, hL_Q⟩⟩ := integrableOn_exp_mul_Icc_Ioi ht hlam
    have hP_cont_m : ContinuousOn (fun s ↦ ‖(transitionOp A t s).comp (P s)‖ *
        (c₀ * Real.exp (-(eps * s)))) (Icc 0 t) :=
      (((continuous_transitionOp_snd hA.continuousOn t).continuousOn.clm_comp
        (hPQ.continuousOn_P hA.continuousOn)).norm.mul
        (continuousOn_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg).continuousOn)).mono Icc_subset_Ici_self
    have hQ_cont_m : ContinuousOn (fun s ↦ ‖(transitionOp A t s).comp (Q s)‖ *
        (c₀ * Real.exp (-(eps * s)))) (Ioi t) :=
      (((continuous_transitionOp_snd hA.continuousOn t).continuousOn.clm_comp
        (hPQ.continuousOn_Q hA.continuousOn)).norm.mul
        (continuousOn_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg).continuousOn)).mono
          (fun s hs ↦ ht.trans hs.le)
    have hP_le_pt : ∀ s ∈ Icc 0 t,
        ‖(transitionOp A t s).comp (P s)‖ * (c₀ * Real.exp (-(eps * s))) ≤
          (C * c₀) * Real.exp (-(lam * (t - s))) := fun s hs ↦ by
      calc ‖(transitionOp A t s).comp (P s)‖ * (c₀ * Real.exp (-(eps * s)))
          ≤ (C * Real.exp (-(lam * (t - s)) + eps₁ * s)) * (c₀ * Real.exp (-(eps * s))) :=
            mul_le_mul_of_nonneg_right (hP_bd t s hs.1 hs.2)
              (mul_nonneg hc₀ (Real.exp_nonneg _))
        _ = (C * c₀) * (Real.exp (-(lam * (t - s)) + eps₁ * s) * Real.exp (-(eps * s))) := by ring
        _ ≤ (C * c₀) * Real.exp (-(lam * (t - s))) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le hc₀)
            rw [← Real.exp_add, Real.exp_le_exp]
            nlinarith [heps, hs.1]
    have hQ_le_pt : ∀ s ∈ Ioi t,
        ‖(transitionOp A t s).comp (Q s)‖ * (c₀ * Real.exp (-(eps * s))) ≤
          (C * c₀) * Real.exp (-(lam * (s - t))) := fun s hs ↦ by
      have hs0 : 0 ≤ s := ht.trans hs.le
      calc ‖(transitionOp A t s).comp (Q s)‖ * (c₀ * Real.exp (-(eps * s)))
          ≤ (C * Real.exp (-(lam * (s - t)) + eps₁ * s)) * (c₀ * Real.exp (-(eps * s))) :=
            mul_le_mul_of_nonneg_right (hQ_bd t s ht hs.le)
              (mul_nonneg hc₀ (Real.exp_nonneg _))
        _ = (C * c₀) * (Real.exp (-(lam * (s - t)) + eps₁ * s) * Real.exp (-(eps * s))) := by ring
        _ ≤ (C * c₀) * Real.exp (-(lam * (s - t))) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le hc₀)
            rw [← Real.exp_add, Real.exp_le_exp]
            nlinarith [heps, hs0]
    have hP_int : IntegrableOn
        (fun s ↦ ‖(transitionOp A t s).comp (P s)‖ * (c₀ * Real.exp (-(eps * s)))) (Icc 0 t) := by
      refine (hI_P.const_mul (C * c₀)).mono' (hP_cont_m.aestronglyMeasurable measurableSet_Icc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg hc₀ (Real.exp_nonneg _)))]
      exact hP_le_pt s hs
    have hQ_int : IntegrableOn
        (fun s ↦ ‖(transitionOp A t s).comp (Q s)‖ * (c₀ * Real.exp (-(eps * s)))) (Ioi t) := by
      refine (hI_Q.const_mul (C * c₀)).mono' (hQ_cont_m.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg hc₀ (Real.exp_nonneg _)))]
      exact hQ_le_pt s hs
    refine ⟨hP_int, hQ_int, ?_⟩
    have hP_sum : ∫ s in Icc 0 t,
          ‖(transitionOp A t s).comp (P s)‖ * (c₀ * Real.exp (-(eps * s))) ≤
        (C * c₀) * (1 / lam) := by
      calc ∫ s in Icc 0 t, ‖(transitionOp A t s).comp (P s)‖ * (c₀ * Real.exp (-(eps * s)))
          ≤ ∫ s in Icc 0 t, (C * c₀) * Real.exp (-(lam * (t - s))) :=
            setIntegral_mono_on hP_int (hI_P.const_mul _) measurableSet_Icc hP_le_pt
        _ = (C * c₀) * ∫ s in Icc 0 t, Real.exp (-(lam * (t - s))) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (C * c₀) * (1 / lam) := mul_le_mul_of_nonneg_left hL_P (mul_nonneg hC.le hc₀)
    have hQ_sum : ∫ s in Ioi t,
          ‖(transitionOp A t s).comp (Q s)‖ * (c₀ * Real.exp (-(eps * s))) ≤
        (C * c₀) * (1 / lam) := by
      calc ∫ s in Ioi t, ‖(transitionOp A t s).comp (Q s)‖ * (c₀ * Real.exp (-(eps * s)))
          ≤ ∫ s in Ioi t, (C * c₀) * Real.exp (-(lam * (s - t))) :=
            setIntegral_mono_on hQ_int (hI_Q.const_mul _) measurableSet_Ioi hQ_le_pt
        _ = (C * c₀) * ∫ s in Ioi t, Real.exp (-(lam * (s - t))) :=
            MeasureTheory.integral_const_mul _ _
        _ = (C * c₀) * (1 / lam) := by rw [hL_Q]
    linarith [hP_sum, hQ_sum, show (C * c₀) * (1 / lam) + (C * c₀) * (1 / lam) =
      2 * C * c₀ / lam by ring]
  have hc2 : HasBoundedGreenIntegral A P Q u (2 * C * kappa / lam) :=
    hgreen_bound hkappa heps_le
  have hc3 : HasContractiveGreenIntegral A P Q v (2 * C * nu / lam) :=
    ⟨(div_lt_one hlam).mpr hq, hgreen_bound hnu le_rfl⟩
  have hc5 : HasIntegrableGrowthBound A K h v := by
    intro τ hτ
    have hrate : 0 < lam - (M + nu) := by linarith
    obtain ⟨h_tail, _⟩ := integrableOn_exp_neg_mul (a := τ) hrate
    let Cτ := C * nu * Real.exp (-(M + nu) * τ)
    have h_prim : ContinuousOn (fun s ↦ ∫ r in τ..s, (‖A r‖ + v r)) (Ici τ) := by
      intro s hs
      have hv_c0 : ContinuousOn v (Ici 0) :=
        continuousOn_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg).continuousOn
      have hint : IntegrableOn (fun r ↦ ‖A r‖ + v r) (uIcc τ (s + 1)) := by
        rw [uIcc_of_le (by linarith [show τ ≤ s from hs])]
        exact ((hA.continuousOn.norm.add hv_c0).mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ))).integrableOn_Icc
      have hpc := intervalIntegral.continuousOn_primitive_interval hint
      rw [uIcc_of_le (by linarith [show τ ≤ s from hs])] at hpc
      have hmem : Icc τ (s + 1) ∈ 𝓝[Ici τ] s := by
        rcases (show τ ≤ s from hs).eq_or_lt with rfl | hlt
        · exact Icc_mem_nhdsGE (by norm_num)
        · exact nhdsWithin_le_nhds (Icc_mem_nhds hlt (by linarith))
      exact (hpc s ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin hmem
    have hmeas : AEStronglyMeasurable
        (fun s ↦ K s * h s * v s * Real.exp (∫ r in τ..s, (‖A r‖ + v r)))
        (volume.restrict (Ici τ)) := by
      have hK_c : ContinuousOn K (Ici τ) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn
      have hh_c : ContinuousOn h (Ici τ) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
      have hv_c : ContinuousOn v (Ici τ) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg)).continuousOn
      exact (((hK_c.mul hh_c).mul hv_c).mul
        (Real.continuous_exp.comp_continuousOn h_prim)).aestronglyMeasurable measurableSet_Ici
    refine ((h_tail.congr_set_ae Ioi_ae_eq_Ici.symm).const_mul Cτ).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hsτ : τ ≤ s := hs
    have hint_le : ∫ r in τ..s, (‖A r‖ + v r) ≤ (M + nu) * (s - τ) := by
      have hint_w : IntervalIntegrable (fun r ↦ ‖A r‖ + v r) volume τ s := by
        have hc : ContinuousOn (fun r ↦ ‖A r‖ + v r) (Icc τ s) :=
          (hA.continuousOn.norm.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ))).add
            (continuousOn_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id).neg).continuousOn)
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hsτ).mpr hc.integrableOn_Icc
      have hint_c : IntervalIntegrable (fun _ : ℝ ↦ M + nu) volume τ s := intervalIntegrable_const
      calc ∫ r in τ..s, (‖A r‖ + v r)
          ≤ ∫ _ in τ..s, (M + nu) := by
            refine intervalIntegral.integral_mono_on hsτ hint_w hint_c fun r hr ↦ ?_
            have hr0 : 0 ≤ r := hτ.trans hr.1
            have hv_le : v r ≤ nu := by
              dsimp only [v]
              calc nu * Real.exp (-(eps₁ * r)) ≤ nu * 1 :=
                    mul_le_mul_of_nonneg_left
                      (Real.exp_le_one_iff.mpr (by nlinarith [heps₁, hr0])) hnu
                _ = nu := mul_one _
            exact add_le_add (hA.norm_le hr0) hv_le
        _ = (M + nu) * (s - τ) := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hnn : 0 ≤ K s * h s * v s * Real.exp (∫ r in τ..s, (‖A r‖ + v r)) := by
      dsimp only [K, h, v]
      positivity
    rw [Real.norm_of_nonneg hnn]
    calc K s * h s * v s * Real.exp (∫ r in τ..s, (‖A r‖ + v r))
        ≤ (C * Real.exp (eps₁ * s)) * Real.exp (-(lam * s)) *
            (nu * Real.exp (-(eps₁ * s))) * Real.exp ((M + nu) * (s - τ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le)
            (by dsimp only [K, h, v]; positivity)
      _ = Cτ * Real.exp (-((lam - (M + nu)) * s)) := by
          dsimp only [Cτ]
          have hpow : (C * Real.exp (eps₁ * s)) * Real.exp (-(lam * s)) *
              (nu * Real.exp (-(eps₁ * s))) * Real.exp ((M + nu) * (s - τ)) =
              (C * nu) * Real.exp (-(M + nu) * τ + -((lam - (M + nu)) * s)) := by
            calc (C * Real.exp (eps₁ * s)) * Real.exp (-(lam * s)) *
                    (nu * Real.exp (-(eps₁ * s))) * Real.exp ((M + nu) * (s - τ))
                = (C * nu) * (Real.exp (eps₁ * s) * Real.exp (-(eps₁ * s)) *
                    Real.exp (-(lam * s)) * Real.exp ((M + nu) * (s - τ))) := by ring
              _ = (C * nu) * (1 * Real.exp (-(lam * s)) * Real.exp ((M + nu) * (s - τ))) := by
                  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              _ = (C * nu) * Real.exp (-(M + nu) * τ + -((lam - (M + nu)) * s)) := by
                  rw [one_mul, ← Real.exp_add]; congr 2; ring
          calc (C * Real.exp (eps₁ * s)) * Real.exp (-(lam * s)) *
                  (nu * Real.exp (-(eps₁ * s))) * Real.exp ((M + nu) * (s - τ))
              = (C * nu) * Real.exp (-(M + nu) * τ + -((lam - (M + nu)) * s)) := hpow
            _ = (C * nu) * (Real.exp (-(M + nu) * τ) * Real.exp (-((lam - (M + nu)) * s))) := by
                rw [Real.exp_add]
            _ = (C * nu * Real.exp (-(M + nu) * τ)) * Real.exp (-((lam - (M + nu)) * s)) := by
                ring
  exact isContDiffTopologicallyEquivalentOn_one hA hf hc1 hc2 hc3 hc4 hc5

/-- **Repaired Corollary 4.6 (`\label{228}`, existential small-`ν` version)**: if `M < λ`,
`ε₁ ≤ ε₀`, and `f` satisfies `(c4)` with `r = 1`, `‖f(s, u)‖ ≤ κ e^{-ε₀ s}`, and
`‖∂_u f(s, u)‖ ≤ ν e^{-ε₁ s}` for sufficiently small `ν > 0` (`0 < ν < min (λ - M) (λ / (2 C))`),
then `x' = A(t) x` and `y' = A(t) y + f(t, y)` are `C^1`-topologically equivalent on `[0, ∞)`. -/
theorem exists_isContDiffTopologicallyEquivalentOn_of_nonuniformExpDichotomy {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M C lam eps₀ eps₁ kappa : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hC : 0 < C) (hlam : 0 < lam)
    (heps₁ : 0 ≤ eps₁) (heps_le : eps₁ ≤ eps₀)
    (hkappa : 0 ≤ kappa) (hM_lt : M < lam)
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hP_bd : ∀ t s, 0 ≤ s → s ≤ t →
      ‖(transitionOp A t s).comp (P s)‖ ≤ C * Real.exp (-(lam * (t - s)) + eps₁ * s))
    (hQ_bd : ∀ t s, 0 ≤ t → t ≤ s →
      ‖(transitionOp A t s).comp (Q s)‖ ≤ C * Real.exp (-(lam * (s - t)) + eps₁ * s)) :
    ∃ nu₀ > 0, ∀ {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {nu : ℝ},
      0 ≤ nu → nu < nu₀ →
      IsBoundedLipschitzPerturbation f
        (fun s ↦ kappa * Real.exp (-(eps₀ * s))) (fun s ↦ nu * Real.exp (-(eps₁ * s))) →
      HasSpatialSmoothness f 1 →
      IsContDiffTopologicallyEquivalentOn A f 1 := by
  refine ⟨min (lam - M) (lam / (2 * C)), lt_min (sub_pos.mpr hM_lt) (div_pos hlam (by positivity)),
    ?_⟩
  intro f nu hnu hnu_lt hf hc4
  have h1 : nu < lam - M := lt_of_lt_of_le hnu_lt (min_le_left _ _)
  have h2 : nu < lam / (2 * C) := lt_of_lt_of_le hnu_lt (min_le_right _ _)
  have hq : 2 * C * nu < lam := (lt_div_iff₀' (by positivity : 0 < 2 * C)).mp h2
  exact isContDiffTopologicallyEquivalentOn_one_of_nonuniformExpDichotomy hA hC hlam heps₁
    heps_le hkappa hnu hPQ hP_bd hQ_bd hf hc4 hq (by linarith)

end DichotomySpecializations

end Papers.arxiv_2107_06745


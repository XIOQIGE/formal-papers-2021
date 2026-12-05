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

public import Papers.arxiv_2107_06745.FirstOrderSmoothness

import Mathlib.Analysis.Calculus.ParametricIntegral
import Papers.arxiv_2107_06745.QuasilinearVariational

/-!
# Second-Order Variational Bounds and `C^2` Smoothness of Nonautonomous Equivalence

This module proves the variational mixed-derivative symmetry, first-order matrix variational
initial value problem, forward and backward second-order Grönwall bounds, `C^2` regularity and
second Fréchet derivative of `η ↦ z*(0; (τ, η))`, and the global `C^2`-topological equivalence
theorem for `x' = A(t) x` and `y' = A(t) y + f(t, y)` on `[0, ∞)`.

## Main declarations

- `Papers.«arxiv-2107.06745».hasDerivWithinAt_fderiv_quasilinearSol_eq_fderiv_deriv`,
  `Papers.«arxiv-2107.06745».hasDerivAt_fderiv_quasilinearSol_eq_fderiv_deriv`,
  `Papers.«arxiv-2107.06745».fderiv_quasilinearSol_ivp`,
  `Papers.«arxiv-2107.06745».norm_iteratedFDeriv_two_quasilinearSol_le`:
  mixed-derivative symmetry `∂_s ∂_η y = ∂_η ∂_s y`, matrix variational IVP on `[0, ∞)`, and
  forward second-order Grönwall norm estimate for `∂²_η y(s, τ, η)`.
- `Papers.«arxiv-2107.06745».auxZSecondDerivIntegrand`,
  `Papers.«arxiv-2107.06745».hasFDerivAt_fderiv_auxZ_zero`,
  `Papers.«arxiv-2107.06745».fderiv_fderiv_auxZ_zero`,
  `Papers.«arxiv-2107.06745».iteratedFDeriv_two_auxZ_zero_apply`,
  `Papers.«arxiv-2107.06745».contDiff_two_auxZ_zero`:
  second Fréchet differentiation under the improper Green integral and `C^2` regularity of
  `η ↦ z*(0; (τ, η))`.
- `Papers.«arxiv-2107.06745».contDiff_two_backwardConj`,
  `Papers.«arxiv-2107.06745».isContDiffDiffeomorph_two_backwardConj`,
  `Papers.«arxiv-2107.06745».isContDiffDiffeomorph_two_forwardConj`,
  `Papers.«arxiv-2107.06745».isContDiffTopologicallyEquivalentWith_two_forwardConj`,
  `Papers.«arxiv-2107.06745».isContDiffTopologicallyEquivalentOn_two`:
  global `C^2` diffeomorphism property of `G(τ, ·)` and `H(τ, ·)` and `C^2`-topological
  equivalence on `[0, ∞)`.

## Source correspondence

Corresponds to Section 5 (Lemma 5.1 through Lemma 5.6, lines 562–752) of
`main.tex` (`arXiv:2107.06745v1`):
- Lemma 5.1 (`\label{224}`, lines 567–657):
  `Papers.«arxiv-2107.06745».contDiff_two_auxZ_zero`.
- Corollary 5.2 (lines 660–663):
  `Papers.«arxiv-2107.06745».auxZSecondDerivIntegrand`,
  `Papers.«arxiv-2107.06745».hasFDerivAt_fderiv_auxZ_zero`,
  `Papers.«arxiv-2107.06745».fderiv_fderiv_auxZ_zero`,
  `Papers.«arxiv-2107.06745».iteratedFDeriv_two_auxZ_zero_apply`.
- Theorem 5.3 (`\label{235}`, lines 665–667):
  `Papers.«arxiv-2107.06745».contDiff_two_backwardConj`,
  `Papers.«arxiv-2107.06745».isContDiffDiffeomorph_two_backwardConj`,
  `Papers.«arxiv-2107.06745».isContDiffDiffeomorph_two_forwardConj`,
  `Papers.«arxiv-2107.06745».isContDiffTopologicallyEquivalentWith_two_forwardConj`,
  `Papers.«arxiv-2107.06745».isContDiffTopologicallyEquivalentOn_two`.
- Lemma 5.4 (`\label{232}`, lines 671–686):
  `Papers.«arxiv-2107.06745».hasDerivWithinAt_fderiv_quasilinearSol_eq_fderiv_deriv`,
  `Papers.«arxiv-2107.06745».hasDerivAt_fderiv_quasilinearSol_eq_fderiv_deriv`.
- Corollary 5.5 (`\label{231}`, lines 689–697):
  `Papers.«arxiv-2107.06745».fderiv_quasilinearSol_ivp`.
- Lemma 5.6 (`\label{243}`, lines 700–752):
  `Papers.«arxiv-2107.06745».norm_iteratedFDeriv_two_quasilinearSol_le`.

## Formalization Notes

- In Lemma 5.1 (`\label{224}`, `main.tex` lines 567–657), the proof establishes Fréchet
  differentiability of `η ↦ ∂_η w*(0; (τ, η))` via dominated convergence; continuity of this
  second derivative in `η` (required for `C^2` regularity) follows by dominated convergence using
  the same `η`-independent integrable bound built from the backward second-order Grönwall bound on
  `[0, τ]` and `(\ref{223})` on `(τ, ∞)`. Local integrability of `V` on compact intervals `[0, b]`
  is assumed explicitly in `norm_iteratedFDeriv_two_quasilinearSol_le` and
  `contDiff_two_auxZ_zero` so that interval integrals of `V` are well-defined.
- In Lemma 5.4 (`\label{232}`, `main.tex` lines 671–674), the time derivative at the boundary
  `s = 0` is stated as a one-sided derivative `HasDerivWithinAt ... (Ici 0) s` (for all `s ≥ 0`)
  and as a two-sided `HasDerivAt` for `s > 0`.
- In Corollary 5.5 (`\label{231}`, `main.tex` lines 689–691) and Lemma 5.6 (`\label{243}`,
  lines 700–703), `main.tex` lists `(c1)`–`(c5)` in the statement, whereas the proofs are
  finite-time variational ODE and Grönwall arguments using only `(c1)`–`(c4)`; `(c5)` is omitted
  from `fderiv_quasilinearSol_ivp` and `norm_iteratedFDeriv_two_quasilinearSol_le`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2107_06745

/-! ### 1. Variational Derivative Symmetry, Matrix IVP, and Second-Order Grönwall Bounds -/

section SecondOrderVariational

private lemma integrableOn_Icc_weights {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v K h : ℝ → ℝ} {p q : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M) (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h) (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q) :
    (∀ b ≥ 0, IntegrableOn u (Icc 0 b)) ∧ (∀ b ≥ 0, IntegrableOn v (Icc 0 b)) :=
  ⟨fun _ hb ↦ integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hr ↦ hf.nonneg_u hr) hc2 hb,
   fun _ hb ↦ integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hr ↦ hf.nonneg_v hr) hc3.hasBoundedGreenIntegral hb⟩

private lemma continuousOn_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E]
    {s : Finset ι} {f : ι → ℝ → E} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : E)) t)
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_smulRight_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E →L[ℝ] ℝ) :
    Continuous (fun v : F ↦ φ.smulRight v) := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖φ‖₊) fun v₁ v₂ ↦ ?_).continuous
  rw [coe_nnNorm, dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg φ) (norm_nonneg _))
    fun x ↦ ?_
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply, ← smul_sub, norm_smul,
    Real.norm_eq_abs]
  calc |φ x| * ‖v₁ - v₂‖ ≤ (‖φ‖ * ‖x‖) * ‖v₁ - v₂‖ :=
        mul_le_mul_of_nonneg_right (φ.le_opNorm x) (norm_nonneg _)
    _ = ‖φ‖ * ‖v₁ - v₂‖ * ‖x‖ := by ring

private lemma euclideanSpace_eq_sum_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x = ∑ i : Fin d, x.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  have hlin := map_sum (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))
    (fun i : Fin d ↦ x.ofLp i • EuclideanSpace.single i (1 : ℝ)) Finset.univ
  have heval := congrFun hlin k
  change x.ofLp k = (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
    (∑ i : Fin d, x.ofLp i • EuclideanSpace.single i (1 : ℝ))) k
  rw [heval, Finset.sum_apply]
  have hterm : ∀ i : Fin d,
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ) (x.ofLp i • EuclideanSpace.single i (1 : ℝ))) k =
        x.ofLp i * (if k = i then (1 : ℝ) else 0) := fun i ↦ by
    have hsm := congrFun (map_smul (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) (x.ofLp i)
      (EuclideanSpace.single i (1 : ℝ))) k
    have hsingle : (WithLp.linearEquiv 2 ℝ (Fin d → ℝ) (EuclideanSpace.single i (1 : ℝ))) k =
        if k = i then (1 : ℝ) else 0 := by
      simp [EuclideanSpace.single]
    simpa only [Pi.smul_apply, smul_eq_mul, hsingle] using hsm
  simp [hterm]

/-- Norm equality between the bilinear `iteratedFDeriv ℝ 2 g x` and the curried second Fréchet
derivative `fderiv ℝ (fderiv ℝ g) x`. -/
lemma norm_iteratedFDeriv_two_eq_norm_fderiv_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 g x‖ = ‖fderiv ℝ (fderiv ℝ g) x‖ := by
  apply le_antisymm
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
    rw [iteratedFDeriv_two_apply, Fin.prod_univ_two, ← mul_assoc]
    exact ((fderiv ℝ (fderiv ℝ g) x (m 0)).le_opNorm (m 1)).trans
      (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ g) x).le_opNorm (m 0)) (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v₀ ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun v₁ ↦ ?_
    have happ : (fderiv ℝ (fderiv ℝ g) x v₀) v₁ = iteratedFDeriv ℝ 2 g x ![v₀, v₁] := by
      simp [iteratedFDeriv_two_apply]
    rw [happ, mul_assoc]
    simpa [Fin.prod_univ_two] using (iteratedFDeriv ℝ 2 g x).le_opNorm ![v₀, v₁]

/-- Mean-value Lipschitz bound on `fderiv ℝ g` from a uniform `iteratedFDeriv ℝ 2` bound. -/
private lemma norm_fderiv_sub_le_of_norm_iteratedFDeriv_two_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {C : ℝ} (hg : ContDiff ℝ 2 g)
    (hC : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C) (x₁ x₂ : E) :
    ‖fderiv ℝ g x₁ - fderiv ℝ g x₂‖ ≤ C * ‖x₁ - x₂‖ := by
  have hd : ∀ x ∈ (univ : Set E), DifferentiableAt ℝ (fderiv ℝ g) x := fun x _ ↦
    (hg.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiable (by norm_num) x
  have hbd : ∀ x ∈ (univ : Set E), ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C := fun x _ ↦ by
    rw [← norm_iteratedFDeriv_two_eq_norm_fderiv_fderiv]
    exact hC x
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le hd hbd (mem_univ x₂) (mem_univ x₁)

/-- Exact Fréchet derivative of `ζ ↦ A s (y(s, τ, ζ)) + f s (y(s, τ, ζ))` at `η`. -/
private lemma fderiv_quasilinearRHS_eq {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc4 : HasSpatialSmoothness f 1)
    (hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b))
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (η : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun ζ ↦ A s (quasilinearSol A f τ ζ s) + f s (quasilinearSol A f τ ζ s)) η =
      (A s + fderiv ℝ (f s) (quasilinearSol A f τ η s)).comp
        (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η) := by
  have hsol_d : DifferentiableAt ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η :=
    (contDiff_quasilinearSol_state hA hf hc4 hu_loc hv_loc hs hτ).differentiable one_ne_zero η
  have hf_d : DifferentiableAt ℝ (f s) (quasilinearSol A f τ η s) :=
    (hc4.contDiff hs).differentiable one_ne_zero _
  have h1 : HasFDerivAt (fun ζ ↦ A s (quasilinearSol A f τ ζ s))
      ((A s).comp (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η)) η :=
    (A s).hasFDerivAt.comp η hsol_d.hasFDerivAt
  have h2 : HasFDerivAt (fun ζ ↦ f s (quasilinearSol A f τ ζ s))
      ((fderiv ℝ (f s) (quasilinearSol A f τ η s)).comp
        (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η)) η :=
    hf_d.hasFDerivAt.comp η hsol_d.hasFDerivAt
  have hadd := (h1.add h2).fderiv
  rw [← ContinuousLinearMap.add_comp] at hadd
  exact hadd

/-- Operator-valued half-line derivative of `t ↦ ∂_η y(t, τ, η)` on `[0, ∞)`, obtained by
differentiating the Duhamel representation `fderiv_quasilinearSol_eq_duhamel_zero`. -/
private lemma hasDerivWithinAt_fderiv_quasilinearSol_Ici {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v : ℝ → ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc4 : HasSpatialSmoothness f 1)
    (hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b))
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (η : EuclideanSpace ℝ (Fin d)) :
    HasDerivWithinAt (fun t ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η)
      ((A s + fderiv ℝ (f s) (quasilinearSol A f τ η s)).comp
        (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η)) (Ici 0) s := by
  let proj : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  let Z : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun t ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η
  let B : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun t ↦ fderiv ℝ (f t) (quasilinearSol A f τ η t)
  have hB_cont : ContinuousOn B (Ici 0) := by
    have hy_c : ContinuousOn (quasilinearSol A f τ η) (Ici 0) := fun t ht ↦
      (hasDerivWithinAt_quasilinearSol hA.continuousOn hf hc4 hu_loc hv_loc hτ ht
        η).continuousWithinAt
    exact hc4.continuousOn_fderiv.comp (continuousOn_id.prodMk hy_c) fun t ht ↦ ⟨ht, mem_univ _⟩
  have hZ_cont : ContinuousOn Z (Ici 0) := by
    have hbasis : ∀ i : Fin d, ContinuousOn (fun t ↦ Z t (EuclideanSpace.single i (1 : ℝ)))
        (Ici 0) := fun i ↦
      (fderiv_quasilinearSol_eq_duhamel_zero hA hf hc4 hu_loc hv_loc hτ η _).2.2
    have hZ_eq : ∀ t, Z t = ∑ i : Fin d,
        (proj i).smulRight (Z t (EuclideanSpace.single i (1 : ℝ))) := fun t ↦ by
      ext x j
      conv_lhs => rw [euclideanSpace_eq_sum_single x]
      have hLx : Z t (∑ i : Fin d, x.ofLp i • EuclideanSpace.single i (1 : ℝ)) =
          ∑ i : Fin d, x.ofLp i • Z t (EuclideanSpace.single i (1 : ℝ)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul (Z t) _ _
      have hproj_x : ∀ i : Fin d, proj i x = x.ofLp i := fun i ↦ rfl
      simp only [hLx, sum_apply, ContinuousLinearMap.smulRight_apply, hproj_x]
    have hsum_cont : ContinuousOn
        (fun t ↦ ∑ i : Fin d,
          (proj i).smulRight (Z t (EuclideanSpace.single i (1 : ℝ)))) (Ici 0) :=
      continuousOn_finset_sum_aux fun i _ ↦
        (continuous_smulRight_clm (proj i)).comp_continuousOn (hbasis i)
    exact hsum_cont.congr fun t _ ↦ hZ_eq t
  let G : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun r ↦ (transitionOp A 0 r).comp ((B r).comp (Z r))
  have hG_cont : ContinuousOn G (Ici 0) :=
    (continuous_transitionOp_snd hA.continuousOn 0).continuousOn.clm_comp (hB_cont.clm_comp hZ_cont)
  have hZ_duh : ∀ t ≥ 0, Z t = (transitionOp A t 0).comp (Z 0 + ∫ r in (0 : ℝ)..t, G r) := by
    intro t ht
    have hG_ii : IntervalIntegrable G volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        (hG_cont.mono Icc_subset_Ici_self).integrableOn_Icc
    ext u₀ i
    have hduh := (fderiv_quasilinearSol_eq_duhamel_zero hA hf hc4 hu_loc hv_loc hτ η u₀).2.1 t ht
    have happ := ContinuousLinearMap.intervalIntegral_apply hG_ii u₀
    have hrhs : (transitionOp A t 0).comp (Z 0 + ∫ r in (0 : ℝ)..t, G r) u₀ =
        transitionOp A t 0 (Z 0 u₀ + ∫ r in (0 : ℝ)..t, G r u₀) := by
      simp only [ContinuousLinearMap.comp_apply, add_apply, happ]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) (hduh.trans hrhs.symm)
  have hG_ext_cont : Continuous fun r : ℝ ↦ G (max r 0) :=
    hG_cont.comp_continuous (continuous_id.max continuous_const) fun r ↦ le_max_right r 0
  have hprim : HasDerivWithinAt (fun t ↦ ∫ r in (0 : ℝ)..t, G r) (G s) (Ici 0) s := by
    have h1 := (hG_ext_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.hasDerivWithinAt
      (s := Ici 0)
    rw [max_eq_left hs] at h1
    refine h1.congr (fun t ht ↦ ?_) ?_
    · refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [max_eq_left (uIcc_of_le ht ▸ hr).1]
    · refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [max_eq_left (uIcc_of_le hs ▸ hr).1]
  have hX_d : HasDerivWithinAt (fun t ↦ transitionOp A t 0)
      ((A s).comp (transitionOp A s 0)) (Ici 0) s :=
    hasDerivWithinAt_transitionOp_fst hA.continuousOn hs 0
  have hcomp_d := hX_d.clm_comp (hprim.const_add (Z 0))
  refine (hcomp_d.congr (fun t ht ↦ hZ_duh t ht) (hZ_duh s hs)).congr_deriv ?_
  have h1 : (transitionOp A s 0).comp (G s) = (B s).comp (Z s) := by
    dsimp only [G]
    rw [← ContinuousLinearMap.comp_assoc, transitionOp_comp_symm hA.continuousOn s 0,
      ContinuousLinearMap.id_comp]
  have h2 : ((A s).comp (transitionOp A s 0)).comp (Z 0 + ∫ r in (0 : ℝ)..s, G r) =
      (A s).comp (Z s) := by
    rw [ContinuousLinearMap.comp_assoc, ← hZ_duh s hs]
  rw [h1, h2, ← ContinuousLinearMap.add_comp, add_comm]

/-- Mixed-derivative symmetry on `[0, ∞)` (one-sided at `s = 0`): under standing conditions
`(c1)`–`(c4)` with `r = 2`, the time derivative of `t ↦ ∂_η y(t, τ, η)` on `[0, ∞)` equals the
spatial Fréchet derivative of `ζ ↦ A(s) y(s, τ, ζ) + f(s, y(s, τ, ζ))` at `η`. -/
theorem hasDerivWithinAt_fderiv_quasilinearSol_eq_fderiv_deriv {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v K h : ℝ → ℝ} {p q : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q)
    (hc4 : HasSpatialSmoothness f 2)
    {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (η : EuclideanSpace ℝ (Fin d)) :
    HasDerivWithinAt (fun t ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η)
      (fderiv ℝ (fun ζ ↦ A s (quasilinearSol A f τ ζ s) + f s (quasilinearSol A f τ ζ s)) η)
      (Ici 0) s := by
  obtain ⟨hu_loc, hv_loc⟩ := integrableOn_Icc_weights hA hf hc1 hc2 hc3
  have hc4_1 : HasSpatialSmoothness f 1 := hc4.of_le le_rfl (by norm_num)
  rw [fderiv_quasilinearRHS_eq hA.continuousOn hf hc4_1 hu_loc hv_loc hτ hs η]
  exact hasDerivWithinAt_fderiv_quasilinearSol_Ici hA hf hc4_1 hu_loc hv_loc hτ hs η

/-- Interior mixed-derivative symmetry for `s > 0`: under standing conditions `(c1)`–`(c4)` with
`r = 2`, the time derivative of `t ↦ ∂_η y(t, τ, η)` at `s > 0` equals the spatial Fréchet
derivative of `ζ ↦ A(s) y(s, τ, ζ) + f(s, y(s, τ, ζ))` at `η`. -/
theorem hasDerivAt_fderiv_quasilinearSol_eq_fderiv_deriv {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v K h : ℝ → ℝ} {p q : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q)
    (hc4 : HasSpatialSmoothness f 2)
    {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 < s) (η : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η)
      (fderiv ℝ (fun ζ ↦ A s (quasilinearSol A f τ ζ s) + f s (quasilinearSol A f τ ζ s)) η) s :=
  (hasDerivWithinAt_fderiv_quasilinearSol_eq_fderiv_deriv hA hf hc1 hc2 hc3 hc4 hτ hs.le
    η).hasDerivAt (Ici_mem_nhds hs)

/-- Matrix variational initial value problem on `[0, ∞)`: under `(c1)`–`(c4)` with `r = 2`,
`z(t) = ∂_η y(t, τ, η)` satisfies `z(τ) = I`, the half-line differential equation
`z'(t) = (A(t) + ∂_u f(t, y(t, τ, η))) ∘ z(t)` for all `t ≥ 0`, and the interior `HasDerivAt`
version for all `t > 0`. -/
theorem fderiv_quasilinearSol_ivp {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v K h : ℝ → ℝ} {p q : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q)
    (hc4 : HasSpatialSmoothness f 2)
    {τ : ℝ} (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ τ) η =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) ∧
      (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η)
        ((A t + fderiv ℝ (f t) (quasilinearSol A f τ η t)).comp
          (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt (fun s ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η)
        ((A t + fderiv ℝ (f t) (quasilinearSol A f τ η t)).comp
          (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η)) t) := by
  obtain ⟨hu_loc, hv_loc⟩ := integrableOn_Icc_weights hA hf hc1 hc2 hc3
  have hc4_1 : HasSpatialSmoothness f 1 := hc4.of_le le_rfl (by norm_num)
  have hinit : fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ τ) η =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    have hid : (fun ζ ↦ quasilinearSol A f τ ζ τ) = id :=
      funext fun ζ ↦ quasilinearSol_init A f τ ζ
    rw [hid, fderiv_id]
  have hd_ici : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η)
      ((A t + fderiv ℝ (f t) (quasilinearSol A f τ η t)).comp
        (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η)) (Ici 0) t := fun t ht ↦
    hasDerivWithinAt_fderiv_quasilinearSol_Ici hA hf hc4_1 hu_loc hv_loc hτ ht η
  exact ⟨hinit, hd_ici, fun t ht ↦ (hd_ici t ht.le).hasDerivAt (Ici_mem_nhds ht)⟩

/-- Difference integral identity and derivative-difference bound for two variational solutions
`z(·, τ, η₁)` and `z(·, τ, η₂)` on `[0, ∞)`. -/
private lemma fderiv_quasilinearSol_sub_integral_and_bound {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v V : ℝ → ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc4 : HasSpatialSmoothness f 2)
    (hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b))
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    (hV_nn : ∀ r ≥ 0, 0 ≤ V r)
    (hV_bd : ∀ r ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f r) y‖ ≤ V r)
    {τ : ℝ} (hτ : 0 ≤ τ) (η₁ η₂ : EuclideanSpace ℝ (Fin d)) :
    let Z₁ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun r ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ r) η₁
    let Z₂ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun r ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ r) η₂
    let Z₁' : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun r ↦ (A r + fderiv ℝ (f r) (quasilinearSol A f τ η₁ r)).comp (Z₁ r)
    let Z₂' : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun r ↦ (A r + fderiv ℝ (f r) (quasilinearSol A f τ η₂ r)).comp (Z₂ r)
    ContinuousOn (fun r ↦ ‖Z₁ r - Z₂ r‖) (Ici 0) ∧
      (∀ t ≥ 0, Z₁ t - Z₂ t = ∫ r in τ..t, (Z₁' r - Z₂' r)) ∧
      (∀ r ≥ 0, ‖Z₁' r - Z₂' r‖ ≤
        (‖A r‖ + v r) * ‖Z₁ r - Z₂ r‖ +
          V r * Real.exp (2 * ∫ q in min r τ..max r τ, (‖A q‖ + v q)) * ‖η₁ - η₂‖) := by
  intro Z₁ Z₂ Z₁' Z₂'
  have hc4_1 : HasSpatialSmoothness f 1 := hc4.of_le le_rfl (by norm_num)
  have hd₁ : ∀ r ≥ 0, HasDerivWithinAt Z₁ (Z₁' r) (Ici 0) r := fun r hr ↦
    hasDerivWithinAt_fderiv_quasilinearSol_Ici hA hf hc4_1 hu_loc hv_loc hτ hr η₁
  have hd₂ : ∀ r ≥ 0, HasDerivWithinAt Z₂ (Z₂' r) (Ici 0) r := fun r hr ↦
    hasDerivWithinAt_fderiv_quasilinearSol_Ici hA hf hc4_1 hu_loc hv_loc hτ hr η₂
  have hZ₁_c : ContinuousOn Z₁ (Ici 0) := fun r hr ↦ (hd₁ r hr).continuousWithinAt
  have hZ₂_c : ContinuousOn Z₂ (Ici 0) := fun r hr ↦ (hd₂ r hr).continuousWithinAt
  have hZ₁'_c : ContinuousOn Z₁' (Ici 0) := by
    have hy_c : ContinuousOn (quasilinearSol A f τ η₁) (Ici 0) := fun r hr ↦
      (hasDerivWithinAt_quasilinearSol hA.continuousOn hf hc4_1 hu_loc hv_loc hτ hr
        η₁).continuousWithinAt
    have hB_c : ContinuousOn (fun r ↦ fderiv ℝ (f r) (quasilinearSol A f τ η₁ r)) (Ici 0) :=
      hc4_1.continuousOn_fderiv.comp (continuousOn_id.prodMk hy_c) fun r hr ↦ ⟨hr, mem_univ _⟩
    exact (hA.continuousOn.add hB_c).clm_comp hZ₁_c
  have hZ₂'_c : ContinuousOn Z₂' (Ici 0) := by
    have hy_c : ContinuousOn (quasilinearSol A f τ η₂) (Ici 0) := fun r hr ↦
      (hasDerivWithinAt_quasilinearSol hA.continuousOn hf hc4_1 hu_loc hv_loc hτ hr
        η₂).continuousWithinAt
    have hB_c : ContinuousOn (fun r ↦ fderiv ℝ (f r) (quasilinearSol A f τ η₂ r)) (Ici 0) :=
      hc4_1.continuousOn_fderiv.comp (continuousOn_id.prodMk hy_c) fun r hr ↦ ⟨hr, mem_univ _⟩
    exact (hA.continuousOn.add hB_c).clm_comp hZ₂_c
  refine ⟨(hZ₁_c.sub hZ₂_c).norm, fun t ht ↦ ?_, fun r hr ↦ ?_⟩
  · have hsub : uIcc τ t ⊆ Ici 0 := fun r hr ↦ le_trans (le_min hτ ht) hr.1
    have hderiv_right : ∀ r ∈ Ioo (min τ t) (max τ t),
        HasDerivWithinAt (Z₁ - Z₂) (Z₁' r - Z₂' r) (Ioi r) r := fun r hr ↦ by
      have hr0 : 0 ≤ r := (le_min hτ ht).trans hr.1.le
      exact ((hd₁ r hr0).sub (hd₂ r hr0)).mono fun s (hs : r < s) ↦ hr0.trans hs.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      ((hZ₁_c.sub hZ₂_c).mono hsub) hderiv_right
      ((hZ₁'_c.sub hZ₂'_c).mono hsub).intervalIntegrable
    dsimp only [Pi.sub_apply] at hftc
    have hinit : Z₁ τ - Z₂ τ = 0 := by
      have hid : (fun ζ ↦ quasilinearSol A f τ ζ τ) = id :=
        funext fun ζ ↦ quasilinearSol_init A f τ ζ
      dsimp only [Z₁, Z₂]
      have hid1 : fderiv ℝ (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) η₁ =
          ContinuousLinearMap.id ℝ _ := fderiv_id
      have hid2 : fderiv ℝ (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) η₂ =
          ContinuousLinearMap.id ℝ _ := fderiv_id
      rw [hid, hid1, hid2, sub_self]
    rw [hinit, sub_zero] at hftc
    exact hftc.symm
  · have hsplit : Z₁' r - Z₂' r =
        (A r + fderiv ℝ (f r) (quasilinearSol A f τ η₁ r)).comp (Z₁ r - Z₂ r) +
          (fderiv ℝ (f r) (quasilinearSol A f τ η₁ r) -
            fderiv ℝ (f r) (quasilinearSol A f τ η₂ r)).comp (Z₂ r) := by
      ext w i
      simp only [Z₁', Z₂', ContinuousLinearMap.comp_apply, add_apply, sub_apply, map_sub]
      abel_nf
    have h1 : ‖(A r + fderiv ℝ (f r) (quasilinearSol A f τ η₁ r)).comp (Z₁ r - Z₂ r)‖ ≤
        (‖A r‖ + v r) * ‖Z₁ r - Z₂ r‖ := by
      calc _ ≤ ‖A r + fderiv ℝ (f r) (quasilinearSol A f τ η₁ r)‖ * ‖Z₁ r - Z₂ r‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖A r‖ + v r) * ‖Z₁ r - Z₂ r‖ :=
            mul_le_mul_of_nonneg_right
              ((norm_add_le _ _).trans (add_le_add le_rfl (hf.norm_fderiv_le hr _)))
              (norm_nonneg _)
    have hB_diff : ‖fderiv ℝ (f r) (quasilinearSol A f τ η₁ r) -
        fderiv ℝ (f r) (quasilinearSol A f τ η₂ r)‖ ≤
        V r * (‖η₁ - η₂‖ * Real.exp (∫ q in min r τ..max r τ, (‖A q‖ + v q))) :=
      (norm_fderiv_sub_le_of_norm_iteratedFDeriv_two_le (hc4.contDiff hr) (hV_bd r hr) _ _).trans
        (mul_le_mul_of_nonneg_left
          (norm_quasilinearSol_sub_le hA.continuousOn hf hc4_1 hu_loc hv_loc hτ hr η₁ η₂)
          (hV_nn r hr))
    have hZ₂_le : ‖Z₂ r‖ ≤ Real.exp (∫ q in min r τ..max r τ, (‖A q‖ + v q)) :=
      norm_fderiv_quasilinearSol_le hA.continuousOn hf hc4_1 hu_loc hv_loc hτ hr η₂
    have h2 : ‖(fderiv ℝ (f r) (quasilinearSol A f τ η₁ r) -
          fderiv ℝ (f r) (quasilinearSol A f τ η₂ r)).comp (Z₂ r)‖ ≤
        V r * Real.exp (2 * ∫ q in min r τ..max r τ, (‖A q‖ + v q)) * ‖η₁ - η₂‖ := by
      calc _ ≤ ‖fderiv ℝ (f r) (quasilinearSol A f τ η₁ r) -
              fderiv ℝ (f r) (quasilinearSol A f τ η₂ r)‖ * ‖Z₂ r‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (V r * (‖η₁ - η₂‖ * Real.exp (∫ q in min r τ..max r τ, (‖A q‖ + v q)))) *
              Real.exp (∫ q in min r τ..max r τ, (‖A q‖ + v q)) :=
            mul_le_mul hB_diff hZ₂_le (norm_nonneg _)
              (mul_nonneg (hV_nn r hr) (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)))
        _ = V r * (Real.exp (∫ q in min r τ..max r τ, (‖A q‖ + v q)) *
              Real.exp (∫ q in min r τ..max r τ, (‖A q‖ + v q))) * ‖η₁ - η₂‖ := by ring
        _ = V r * Real.exp (2 * ∫ q in min r τ..max r τ, (‖A q‖ + v q)) * ‖η₁ - η₂‖ := by
            rw [← Real.exp_add, two_mul]
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Forward second-order Grönwall bound on `∂²_η y(s, τ, η)`: under `(c1)`–`(c4)` with `r = 2`
and a nonnegative locally integrable bound `V` satisfying `‖∂²_u f(s, u)‖ ≤ V(s)` for all
`s ≥ 0` and `u ∈ ℝ^d`, for every `0 ≤ τ ≤ s` and `η ∈ ℝ^d`,
`‖∂²_η y(s, τ, η)‖ ≤`
`exp (∫ r in τ..s, (‖A r‖ + v r)) * ∫ r in τ..s, V r * exp (2 * ∫ q in τ..r, (‖A q‖ + v q))`. -/
theorem norm_iteratedFDeriv_two_quasilinearSol_le {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v K h V : ℝ → ℝ} {p q : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q)
    (hc4 : HasSpatialSmoothness f 2)
    (hV_nn : ∀ r ≥ 0, 0 ≤ V r)
    (hV_loc : ∀ b ≥ 0, IntegrableOn V (Icc 0 b))
    (hV_bd : ∀ r ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f r) y‖ ≤ V r)
    {τ s : ℝ} (hτ : 0 ≤ τ) (hτs : τ ≤ s) (η : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ ≤
      Real.exp (∫ r in τ..s, (‖A r‖ + v r)) *
        ∫ r in τ..s, V r * Real.exp (2 * ∫ q in τ..r, (‖A q‖ + v q)) := by
  obtain ⟨hu_loc, hv_loc⟩ := integrableOn_Icc_weights hA hf hc1 hc2 hc3
  let ww : ℝ → ℝ := fun r ↦ ‖A r‖ + v r
  have hww_nn : ∀ r ≥ 0, 0 ≤ ww r := fun r hr ↦ add_nonneg (norm_nonneg _) (hf.nonneg_v hr)
  have hww_loc : ∀ b ≥ 0, IntegrableOn ww (Icc 0 b) := fun b hb ↦
    (hA.continuousOn.mono Icc_subset_Ici_self).norm.integrableOn_Icc.add (hv_loc b hb)
  have hs0 : 0 ≤ s := hτ.trans hτs
  let C_int : ℝ := ∫ r in τ..s, V r * Real.exp (2 * ∫ q in τ..r, ww q)
  have hC_nn : 0 ≤ C_int :=
    intervalIntegral.integral_nonneg hτs fun r hr ↦
      mul_nonneg (hV_nn r (hτ.trans hr.1)) (Real.exp_nonneg _)
  let L : ℝ := Real.exp (∫ r in τ..s, ww r) * C_int
  have hL_nn : 0 ≤ L := mul_nonneg (Real.exp_nonneg _) hC_nn
  have hexp_cont : ContinuousOn (fun r ↦ Real.exp (2 * ∫ q in τ..r, ww q)) (Icc τ s) := by
    have hww_u : IntegrableOn ww (uIcc τ s) := by
      rw [uIcc_of_le hτs]
      exact (hww_loc s hs0).mono_set (Icc_subset_Icc_left hτ)
    have hprim := intervalIntegral.continuousOn_primitive_interval hww_u
    rw [uIcc_of_le hτs] at hprim
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hprim)
  have hVexp_int : IntegrableOn (fun r ↦ V r * Real.exp (2 * ∫ q in τ..r, ww q)) (Icc τ s) :=
    ((hV_loc s hs0).mono_set (Icc_subset_Icc_left hτ)).mul_continuousOn hexp_cont isCompact_Icc
  have hlip : LipschitzWith L.toNNReal
      (fun ζ ↦ fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) ζ) := by
    refine LipschitzWith.of_dist_le_mul fun η₁ η₂ ↦ ?_
    rw [Real.coe_toNNReal L hL_nn, dist_eq_norm, dist_eq_norm]
    obtain ⟨hdiff_c, hdiff_int, hdiff_bd⟩ :=
      fderiv_quasilinearSol_sub_integral_and_bound hA hf hc4 hu_loc hv_loc hV_nn hV_bd hτ η₁ η₂
    have hgron := le_mul_exp_of_le_add_integral_Icc_left (a := τ) (b := s)
      (C := C_int * ‖η₁ - η₂‖) (mul_nonneg hC_nn (norm_nonneg _))
      (hdiff_c.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ)))
      (fun _ _ ↦ norm_nonneg _) (fun r hr ↦ hww_nn r (hτ.trans hr.1))
      ((hww_loc s hs0).mono_set (Icc_subset_Icc_left hτ))
      (fun t ht ↦ ?_) ⟨hτs, le_rfl⟩
    · calc ‖fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) η₁ -
              fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) η₂‖
          ≤ (C_int * ‖η₁ - η₂‖) * Real.exp (∫ r in τ..s, ww r) := hgron
        _ = L * ‖η₁ - η₂‖ := by dsimp only [L]; ring
    · have hi1 : IntervalIntegrable
          (fun r ↦ ww r * ‖fderiv ℝ (fun z ↦ quasilinearSol A f τ z r) η₁ -
            fderiv ℝ (fun z ↦ quasilinearSol A f τ z r) η₂‖) volume τ t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (((hww_loc s hs0).mono_set (Icc_subset_Icc hτ ht.2)).mul_continuousOn
            (hdiff_c.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ))) isCompact_Icc)
      have hi2 : IntervalIntegrable
          (fun r ↦ V r * Real.exp (2 * ∫ q in τ..r, ww q) * ‖η₁ - η₂‖) volume τ t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hVexp_int.mono_set (Icc_subset_Icc_right ht.2)).mul_const _)
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun r hr ↦ by
          have hr' := hdiff_bd r (hτ.trans hr.1.le)
          rwa [min_eq_right hr.1.le, max_eq_left hr.1.le] at hr')
        (hi1.add hi2)
      have hmono_C : ∫ r in τ..t, V r * Real.exp (2 * ∫ q in τ..r, ww q) ≤ C_int := by
        dsimp only [C_int]
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hτs]
        exact setIntegral_mono_set (hVexp_int.mono_set Ioc_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
            mul_nonneg (hV_nn r (hτ.trans hr.1.le)) (Real.exp_nonneg _))
          (Eventually.of_forall fun _ hr ↦ Ioc_subset_Ioc_right ht.2 hr)
      rw [hdiff_int t (hτ.trans ht.1)]
      calc _ ≤ ∫ r in τ..t, (ww r * ‖fderiv ℝ (fun z ↦ quasilinearSol A f τ z r) η₁ -
                fderiv ℝ (fun z ↦ quasilinearSol A f τ z r) η₂‖ +
              V r * Real.exp (2 * ∫ q in τ..r, ww q) * ‖η₁ - η₂‖) := hnorm_le
        _ = (∫ r in τ..t, ww r * ‖fderiv ℝ (fun z ↦ quasilinearSol A f τ z r) η₁ -
                fderiv ℝ (fun z ↦ quasilinearSol A f τ z r) η₂‖) +
              (∫ r in τ..t, V r * Real.exp (2 * ∫ q in τ..r, ww q)) * ‖η₁ - η₂‖ := by
            rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const]
        _ ≤ C_int * ‖η₁ - η₂‖ +
              ∫ r in τ..t, ww r * ‖fderiv ℝ (fun z ↦ quasilinearSol A f τ z r) η₁ -
                fderiv ℝ (fun z ↦ quasilinearSol A f τ z r) η₂‖ := by
            linarith [mul_le_mul_of_nonneg_right hmono_C (norm_nonneg (η₁ - η₂))]
  rw [norm_iteratedFDeriv_two_eq_norm_fderiv_fderiv]
  simpa only [Real.coe_toNNReal L hL_nn] using norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := η) hlip

/-- Backward uniform bound on `‖∂²_η y(s, τ, η)‖` and spatial Lipschitz bound on `∂_η y(s, τ, ·)`
for all `s ∈ [0, τ]`. -/
private lemma exists_bound_iteratedFDeriv_two_quasilinearSol_Icc {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v K h V : ℝ → ℝ} {p q : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q)
    (hc4 : HasSpatialSmoothness f 2)
    (hV_nn : ∀ r ≥ 0, 0 ≤ V r)
    (hV_loc : ∀ b ≥ 0, IntegrableOn V (Icc 0 b))
    (hV_bd : ∀ r ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f r) y‖ ≤ V r)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ Cτ ≥ 0, ∀ s ∈ Icc 0 τ,
      (∀ η₁ η₂,
        ‖fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η₁ -
          fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η₂‖ ≤ Cτ * ‖η₁ - η₂‖) ∧
      (∀ η, ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ ≤ Cτ) := by
  obtain ⟨hu_loc, hv_loc⟩ := integrableOn_Icc_weights hA hf hc1 hc2 hc3
  let ww : ℝ → ℝ := fun r ↦ ‖A r‖ + v r
  have hww_nn : ∀ r ≥ 0, 0 ≤ ww r := fun r hr ↦ add_nonneg (norm_nonneg _) (hf.nonneg_v hr)
  have hww_int : IntegrableOn ww (Icc 0 τ) :=
    (hA.continuousOn.mono Icc_subset_Ici_self).norm.integrableOn_Icc.add (hv_loc τ hτ)
  let Eτ : ℝ := Real.exp (∫ r in Icc 0 τ, ww r)
  let Dτ : ℝ := (∫ r in Icc 0 τ, V r) * Eτ ^ 2
  have hEτ_nn : 0 ≤ Eτ := Real.exp_nonneg _
  have hDτ_nn : 0 ≤ Dτ :=
    mul_nonneg (setIntegral_nonneg measurableSet_Icc fun r hr ↦ hV_nn r hr.1) (sq_nonneg _)
  have hC_nn : 0 ≤ Dτ * Eτ := mul_nonneg hDτ_nn hEτ_nn
  have hlip_all : ∀ s ∈ Icc 0 τ, ∀ η₁ η₂,
      ‖fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η₁ -
        fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η₂‖ ≤ (Dτ * Eτ) * ‖η₁ - η₂‖ := by
    intro s hs η₁ η₂
    obtain ⟨hdiff_c, hdiff_int, hdiff_bd⟩ :=
      fderiv_quasilinearSol_sub_integral_and_bound hA hf hc4 hu_loc hv_loc hV_nn hV_bd hτ η₁ η₂
    have hgron := le_mul_exp_of_le_add_integral_Icc_right (a := 0) (b := τ)
      (C := Dτ * ‖η₁ - η₂‖) (mul_nonneg hDτ_nn (norm_nonneg _))
      (hdiff_c.mono Icc_subset_Ici_self) (fun _ _ ↦ norm_nonneg _)
      (fun r hr ↦ hww_nn r hr.1) hww_int (fun t ht ↦ ?_) hs
    · have hexp_le : Real.exp (∫ r in s..τ, ww r) ≤ Eτ := by
        dsimp only [Eτ]
        refine Real.exp_le_exp.mpr ?_
        rw [intervalIntegral.integral_of_le hs.2]
        exact setIntegral_mono_set hww_int
          (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦ hww_nn r hr.1)
          (Eventually.of_forall fun _ hr ↦ Icc_subset_Icc_left hs.1 (Ioc_subset_Icc_self hr))
      calc _ ≤ (Dτ * ‖η₁ - η₂‖) * Real.exp (∫ r in s..τ, ww r) := hgron
        _ ≤ (Dτ * ‖η₁ - η₂‖) * Eτ :=
            mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hDτ_nn (norm_nonneg _))
        _ = (Dτ * Eτ) * ‖η₁ - η₂‖ := by ring
    · have hi1 : IntervalIntegrable
          (fun r ↦ ww r * ‖fderiv ℝ (fun z ↦ quasilinearSol A f τ z r) η₁ -
            fderiv ℝ (fun z ↦ quasilinearSol A f τ z r) η₂‖) volume t τ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          ((hww_int.mono_set (Icc_subset_Icc_left ht.1)).mul_continuousOn
            (hdiff_c.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht.1))) isCompact_Icc)
      have hi2 : IntervalIntegrable (fun r ↦ V r * Eτ ^ 2 * ‖η₁ - η₂‖) volume t τ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          ((((hV_loc τ hτ).mono_set (Icc_subset_Icc_left ht.1)).mul_const (Eτ ^ 2)).mul_const _)
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le ht.2
        (Eventually.of_forall fun r hr ↦ by
          have hr0 : 0 ≤ r := ht.1.trans hr.1.le
          have hr' := hdiff_bd r hr0
          rw [min_eq_left hr.2, max_eq_right hr.2] at hr'
          have hexp2 : Real.exp (2 * ∫ q in r..τ, ww q) ≤ Eτ ^ 2 := by
            have h1 : Real.exp (∫ q in r..τ, ww q) ≤ Eτ := by
              dsimp only [Eτ]
              refine Real.exp_le_exp.mpr ?_
              rw [intervalIntegral.integral_of_le hr.2]
              exact setIntegral_mono_set hww_int
                (ae_restrict_of_forall_mem measurableSet_Icc fun q hq ↦ hww_nn q hq.1)
                (Eventually.of_forall fun _ hq ↦ Icc_subset_Icc_left hr0 (Ioc_subset_Icc_self hq))
            rw [two_mul, Real.exp_add, sq]
            exact mul_le_mul h1 h1 (Real.exp_nonneg _) hEτ_nn
          exact hr'.trans (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp2 (hV_nn r hr0)) (norm_nonneg _))))
        (hi1.add hi2)
      have hV_mono : ∫ r in t..τ, V r ≤ ∫ r in Icc 0 τ, V r := by
        rw [intervalIntegral.integral_of_le ht.2]
        exact setIntegral_mono_set (hV_loc τ hτ)
          (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦ hV_nn r hr.1)
          (Eventually.of_forall fun _ hr ↦ Icc_subset_Icc_left ht.1 (Ioc_subset_Icc_self hr))
      rw [hdiff_int t ht.1, intervalIntegral.integral_symm t τ, norm_neg]
      calc _ ≤ ∫ r in t..τ, (ww r * ‖fderiv ℝ (fun z ↦ quasilinearSol A f τ z r) η₁ -
                fderiv ℝ (fun z ↦ quasilinearSol A f τ z r) η₂‖ +
              V r * Eτ ^ 2 * ‖η₁ - η₂‖) := hnorm_le
        _ = (∫ r in t..τ, ww r * ‖fderiv ℝ (fun z ↦ quasilinearSol A f τ z r) η₁ -
                fderiv ℝ (fun z ↦ quasilinearSol A f τ z r) η₂‖) +
              ((∫ r in t..τ, V r) * Eτ ^ 2) * ‖η₁ - η₂‖ := by
            rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const,
              intervalIntegral.integral_mul_const]
        _ ≤ Dτ * ‖η₁ - η₂‖ +
              ∫ r in t..τ, ww r * ‖fderiv ℝ (fun z ↦ quasilinearSol A f τ z r) η₁ -
                fderiv ℝ (fun z ↦ quasilinearSol A f τ z r) η₂‖ := by
            have hle1 : ((∫ r in t..τ, V r) * Eτ ^ 2) * ‖η₁ - η₂‖ ≤ Dτ * ‖η₁ - η₂‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV_mono (sq_nonneg _))
                (norm_nonneg _)
            linarith
  refine ⟨Dτ * Eτ, hC_nn, fun s hs ↦ ⟨hlip_all s hs, fun η ↦ ?_⟩⟩
  have hlip : LipschitzWith (Dτ * Eτ).toNNReal
      (fun ζ ↦ fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) ζ) :=
    LipschitzWith.of_dist_le_mul fun η₁ η₂ ↦ by
      rw [Real.coe_toNNReal _ hC_nn, dist_eq_norm, dist_eq_norm]
      exact hlip_all s hs η₁ η₂
  rw [norm_iteratedFDeriv_two_eq_norm_fderiv_fderiv]
  simpa only [Real.coe_toNNReal _ hC_nn] using norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := η) hlip

end SecondOrderVariational

/-! ### 2. Second Fréchet Derivative and `C^2` Regularity of `η ↦ z*(0; (τ, η))` -/

section AuxZZeroSecondOrder

/-- Curried bilinear integrand for the second spatial Fréchet derivative of
`η ↦ -∫₀^∞ G(0, s) f(s, y(s, τ, η)) ds`, sending `(v₀, v₁)` to
`G(0, s) (∂_u f(s, y) (∂²_η y(v₀, v₁)) + ∂²_u f(s, y)(∂_η y v₀, ∂_η y v₁))`. -/
noncomputable def auxZSecondDerivIntegrand {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (η : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let E := EuclideanSpace ℝ (Fin d)
  let y_s : E := quasilinearSol A f τ η s
  let Dy_s : E →L[ℝ] E := fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η
  let D2y_s : E →L[ℝ] E →L[ℝ] E :=
    fderiv ℝ (fun z ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) z) η
  let Df_s : E →L[ℝ] E := fderiv ℝ (f s) y_s
  let D2f_s : E →L[ℝ] E →L[ℝ] E := fderiv ℝ (fderiv ℝ (f s)) y_s
  let compL := ContinuousLinearMap.compL ℝ E E E
  (compL (greenOp A P Q 0 s)).comp
    ((compL Df_s).comp D2y_s + (compL.flip Dy_s).comp (D2f_s.comp Dy_s))

lemma auxZSecondDerivIntegrand_def {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (η : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    auxZSecondDerivIntegrand A P Q f τ η s =
      let E := EuclideanSpace ℝ (Fin d)
      let compL := ContinuousLinearMap.compL ℝ E E E
      (compL (greenOp A P Q 0 s)).comp
        ((compL (fderiv ℝ (f s) (quasilinearSol A f τ η s))).comp
            (fderiv ℝ (fun z ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) z) η) +
          (compL.flip (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η)).comp
            ((fderiv ℝ (fderiv ℝ (f s)) (quasilinearSol A f τ η s)).comp
              (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η))) := rfl

@[simp, grind =]
lemma auxZSecondDerivIntegrand_apply_apply {d : ℕ}
    (A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (η : EuclideanSpace ℝ (Fin d)) (s : ℝ) (v₀ v₁ : EuclideanSpace ℝ (Fin d)) :
    (auxZSecondDerivIntegrand A P Q f τ η s v₀) v₁ =
      greenOp A P Q 0 s
        (fderiv ℝ (f s) (quasilinearSol A f τ η s)
            (iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η ![v₀, v₁]) +
          iteratedFDeriv ℝ 2 (f s) (quasilinearSol A f τ η s)
            (fun i ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η (![v₀, v₁] i))) := by
  simp only [auxZSecondDerivIntegrand_def, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, map_add,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private lemma continuousOn_clm2_of_basis {d : ℕ} {t : Set ℝ}
    {L : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hcoord : ∀ i j : Fin d, ContinuousOn
      (fun s ↦ (L s (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single j (1 : ℝ))) t) :
    ContinuousOn L t := by
  let proj : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hdecomp : ∀ s, L s = ∑ i : Fin d, (proj i).smulRight
      (∑ j : Fin d, (proj j).smulRight ((L s (e i)) (e j))) := fun s ↦ by
    ext x y k
    have hLx : L s x = ∑ i : Fin d, x.ofLp i • L s (e i) := by
      conv_lhs => rw [euclideanSpace_eq_sum_single x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul (L s) _ _
    have hLxy : ∀ i : Fin d, (L s (e i)) y = ∑ j : Fin d, y.ofLp j • (L s (e i)) (e j) := fun i ↦ by
      conv_lhs => rw [euclideanSpace_eq_sum_single y]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul (L s (e i)) _ _
    have hpx : ∀ i : Fin d, proj i x = x.ofLp i := fun i ↦ rfl
    have hpy : ∀ j : Fin d, proj j y = y.ofLp j := fun j ↦ rfl
    simp only [hLx, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hpx, hpy, hLxy]
  exact (continuousOn_finset_sum_aux fun i _ ↦
    (continuous_smulRight_clm (proj i)).comp_continuousOn <|
      continuousOn_finset_sum_aux fun j _ ↦
        (continuous_smulRight_clm (proj j)).comp_continuousOn (hcoord i j)).congr
    fun s _ ↦ hdecomp s

private lemma aestronglyMeasurable_auxZSecondDerivIntegrand {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc4 : HasSpatialSmoothness f 2)
    (hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b))
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (auxZSecondDerivIntegrand A P Q f τ η) (volume.restrict (Ici 0)) := by
  have hc4_1 : HasSpatialSmoothness f 1 := hc4.of_le le_rfl (by norm_num)
  have hm_G : AEStronglyMeasurable (fun s ↦ greenOp A P Q 0 s) (volume.restrict (Ici 0)) :=
    aestronglyMeasurable_greenOp_snd hA hPQ 0
  have hy_c : ContinuousOn (quasilinearSol A f τ η) (Ioi 0) := fun s hs ↦
    (hasDerivAt_quasilinearSol hA hf hc4_1 hu_loc hv_loc hτ hs η).continuousAt.continuousWithinAt
  have hDf_c : ContinuousOn (fun s ↦ fderiv ℝ (f s) (quasilinearSol A f τ η s)) (Ioi 0) :=
    hc4_1.continuousOn_fderiv.comp (continuousOn_id.prodMk hy_c)
      fun s (hs : 0 < s) ↦ ⟨hs.le, mem_univ _⟩
  have hD2f_c : ContinuousOn
      (fun s ↦ fderiv ℝ (fderiv ℝ (f s)) (quasilinearSol A f τ η s)) (Ioi 0) := by
    refine continuousOn_clm2_of_basis fun i j ↦ ?_
    let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
    have hev_cont : Continuous
        (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)) ↦ M ![ei, ej]) := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun M₁ M₂ ↦ ?_).continuous
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      have h1 := (M₁ - M₂).le_opNorm ![ei, ej]
      have hne : ‖ei‖ = 1 ∧ ‖ej‖ = 1 := ⟨by simp [ei], by simp [ej]⟩
      simpa [Fin.prod_univ_two, hne.1, hne.2] using h1
    have hjoint : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ 2 (f p.1) p.2 ![ei, ej])
        (Ici 0 ×ˢ univ) :=
      hev_cont.comp_continuousOn (hc4.continuousOn_iteratedFDeriv le_rfl)
    refine (hjoint.comp (continuousOn_id.prodMk hy_c)
      fun s (hs : 0 < s) ↦ ⟨hs.le, mem_univ _⟩).congr fun s _ ↦ ?_
    simp [iteratedFDeriv_two_apply, ei, ej]
  have hDy_c : ContinuousOn (fun s ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η) (Ioi 0) :=
    fun s hs ↦
      (hasDerivAt_fderiv_quasilinearSol hA hf hc4_1 hu_loc hv_loc hτ hs
        η).continuousAt.continuousWithinAt
  have hD2y_c : ContinuousOn
      (fun s ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) z) η) (Ioi 0) := by
    refine continuousOn_clm2_of_basis fun i j s hs ↦ ?_
    let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
    have hd := hasDerivAt_iteratedFDeriv_two_quasilinearSol hA hf hc4 hu_loc hv_loc hτ hs η
      ![ei, ej]
    have heq : (fun r ↦ iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ r) η ![ei, ej]) =
        fun r ↦ (fderiv ℝ (fun z ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ r) z) η ei) ej := by
      ext r k; simp [iteratedFDeriv_two_apply]
    rw [heq] at hd
    exact hd.continuousAt.continuousWithinAt
  let compL := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  have hinner_c : ContinuousOn
      (fun s ↦ (compL (fderiv ℝ (f s) (quasilinearSol A f τ η s))).comp
          (fderiv ℝ (fun z ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) z) η) +
        (compL.flip (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η)).comp
          ((fderiv ℝ (fderiv ℝ (f s)) (quasilinearSol A f τ η s)).comp
            (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η))) (Ioi 0) :=
    ((compL.continuous.comp_continuousOn hDf_c).clm_comp hD2y_c).add
      ((compL.flip.continuous.comp_continuousOn hDy_c).clm_comp (hD2f_c.clm_comp hDy_c))
  have hm_inner : AEStronglyMeasurable
      (fun s ↦ (compL (fderiv ℝ (f s) (quasilinearSol A f τ η s))).comp
          (fderiv ℝ (fun z ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) z) η) +
        (compL.flip (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η)).comp
          ((fderiv ℝ (fderiv ℝ (f s)) (quasilinearSol A f τ η s)).comp
            (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η))) (volume.restrict (Ici 0)) := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact hinner_c.aestronglyMeasurable measurableSet_Ioi
  have hm_Gcomp : AEStronglyMeasurable (fun s ↦ compL (greenOp A P Q 0 s))
      (volume.restrict (Ici 0)) :=
    compL.continuous.comp_aestronglyMeasurable hm_G
  exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))).continuous₂.comp_aestronglyMeasurable
    (hm_Gcomp.prodMk hm_inner)

section WithSecondOrderBounds

variable {d : ℕ}
  {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {M : ℝ} {u v K h V : ℝ → ℝ} {pi : ℝ → ℝ → ℝ} {p q : ℝ}

/-- Global `η`-independent integrable dominator on `[0, ∞)` for both the difference quotient
Lipschitz bound and the norm of `auxZSecondDerivIntegrand`. -/
private lemma exists_auxZSecondDerivIntegrand_dominator
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q)
    (hc4 : HasSpatialSmoothness f 2)
    (hV_nn : ∀ s ≥ 0, 0 ≤ V s)
    (hV_loc : ∀ b ≥ 0, IntegrableOn V (Icc 0 b))
    (hpi_nn : ∀ τ ≥ 0, ∀ s ≥ τ, 0 ≤ pi τ s)
    (hV_bd : ∀ s ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f s) y‖ ≤ V s)
    (hpi_bd : ∀ τ ≥ 0, ∀ s ≥ τ, ∀ η,
      ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ ≤ pi τ s)
    (h223 : ∀ τ ≥ 0, IntegrableOn
      (fun s ↦ K s * h s *
        (pi τ s * v s + V s * (Real.exp (∫ r in τ..s, (‖A r‖ + v r))) ^ 2)) (Ici τ))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ici 0) ∧
      (∀ s ≥ 0, ∀ ζ η : EuclideanSpace ℝ (Fin d),
        ‖(greenOp A P Q 0 s).comp ((fderiv ℝ (f s) (quasilinearSol A f τ ζ s)).comp
            (fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) ζ)) -
          (greenOp A P Q 0 s).comp ((fderiv ℝ (f s) (quasilinearSol A f τ η s)).comp
            (fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) η))‖ ≤ B s * ‖ζ - η‖) ∧
      (∀ s ≥ 0, ∀ η : EuclideanSpace ℝ (Fin d),
        ‖auxZSecondDerivIntegrand A P Q f τ η s‖ ≤ B s) := by
  obtain ⟨hu_loc, hv_loc⟩ := integrableOn_Icc_weights hA hf hc1 hc2 hc3
  have hc4_1 : HasSpatialSmoothness f 1 := hc4.of_le le_rfl (by norm_num)
  let ww : ℝ → ℝ := fun r ↦ ‖A r‖ + v r
  have hww_nn : ∀ r ≥ 0, 0 ≤ ww r := fun r hr ↦ add_nonneg (norm_nonneg _) (hf.nonneg_v hr)
  have hww_int : IntegrableOn ww (Icc 0 τ) :=
    (hA.continuousOn.mono Icc_subset_Ici_self).norm.integrableOn_Icc.add (hv_loc τ hτ)
  obtain ⟨Cτ, hCτ_nn, hCτ⟩ := exists_bound_iteratedFDeriv_two_quasilinearSol_Icc
    hA hf hc1 hc2 hc3 hc4 hV_nn hV_loc hV_bd hτ
  have hsub_0τ : Icc (0 : ℝ) τ ⊆ Ici 0 := Icc_subset_Ici_self
  obtain ⟨MK₀, hMK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hc1.continuousOn_K.mul hc1.continuousOn_h).mono hsub_0τ)
  set MK := max MK₀ 0
  have hMK_nn : 0 ≤ MK := le_max_right _ _
  have hKh_le : ∀ s ∈ Icc 0 τ, K s * h s ≤ MK := fun s hs ↦ by
    have h1 := hMK₀ s hs
    dsimp only [Pi.mul_apply] at h1
    rw [Real.norm_of_nonneg (mul_nonneg (hc1.nonneg_K hs.1) (hc1.pos_h hs.1).le)] at h1
    exact h1.trans (le_max_left _ _)
  set Eτ := Real.exp (∫ r in Icc 0 τ, ww r)
  have hEτ_nn : 0 ≤ Eτ := Real.exp_nonneg _
  classical
  let B : ℝ → ℝ := fun s ↦
    if s ≤ τ then MK * (Cτ * v s + Eτ ^ 2 * V s)
    else K s * h s * (pi τ s * v s + V s * (Real.exp (∫ r in τ..s, ww r)) ^ 2)
  have hB_int : IntegrableOn B (Ici 0) := by
    rw [← Icc_union_Ioi_eq_Ici hτ, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have h1 : IntegrableOn (fun s ↦ MK * (Cτ * v s + Eτ ^ 2 * V s)) (Icc 0 τ) :=
        (((hv_loc τ hτ).const_mul Cτ).add ((hV_loc τ hτ).const_mul (Eτ ^ 2))).const_mul MK
      exact h1.congr_fun (fun s hs ↦ by simp [B, hs.2]) measurableSet_Icc
    · have h2 : IntegrableOn
          (fun s ↦ K s * h s * (pi τ s * v s + V s * (Real.exp (∫ r in τ..s, ww r)) ^ 2))
          (Ioi τ) := (h223 τ hτ).mono_set Ioi_subset_Ici_self
      exact h2.congr_fun (fun s (hs : τ < s) ↦ by simp [B, not_le.mpr hs]) measurableSet_Ioi
  have hB_eq_le : ∀ s ∈ Icc 0 τ,
      ‖greenOp A P Q 0 s‖ ≤ MK ∧ Real.exp (∫ r in min s τ..max s τ, ww r) ≤ Eτ := fun s hs ↦ by
    refine ⟨(norm_greenOp_zero_le hc1 hs.1).trans (hKh_le s hs), ?_⟩
    dsimp only [Eτ]
    refine Real.exp_le_exp.mpr ?_
    rw [min_eq_left hs.2, max_eq_right hs.2, intervalIntegral.integral_of_le hs.2]
    exact setIntegral_mono_set hww_int
      (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦ hww_nn r hr.1)
      (Eventually.of_forall fun _ hr ↦ Icc_subset_Icc_left hs.1 (Ioc_subset_Icc_self hr))
  refine ⟨B, hB_int, fun s hs0 ζ η ↦ ?_, fun s hs0 η ↦ ?_⟩
  · have hsplit : (greenOp A P Q 0 s).comp ((fderiv ℝ (f s) (quasilinearSol A f τ ζ s)).comp
          (fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) ζ)) -
        (greenOp A P Q 0 s).comp ((fderiv ℝ (f s) (quasilinearSol A f τ η s)).comp
          (fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) η)) =
        (greenOp A P Q 0 s).comp
          ((fderiv ℝ (f s) (quasilinearSol A f τ ζ s)).comp
              (fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) ζ -
                fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) η) +
            (fderiv ℝ (f s) (quasilinearSol A f τ ζ s) -
              fderiv ℝ (f s) (quasilinearSol A f τ η s)).comp
              (fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) η)) := by
      ext w i
      simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, map_add, map_sub]
      abel_nf
    have hterm1 : ‖(fderiv ℝ (f s) (quasilinearSol A f τ ζ s)).comp
          (fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) ζ -
            fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) η)‖ ≤
        v s * ‖fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) ζ -
          fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) η‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hf.norm_fderiv_le hs0 _) (norm_nonneg _))
    have hterm2 : ‖(fderiv ℝ (f s) (quasilinearSol A f τ ζ s) -
            fderiv ℝ (f s) (quasilinearSol A f τ η s)).comp
          (fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) η)‖ ≤
        V s * (Real.exp (∫ r in min s τ..max s τ, ww r)) ^ 2 * ‖ζ - η‖ := by
      have hDf := (norm_fderiv_sub_le_of_norm_iteratedFDeriv_two_le (hc4.contDiff hs0)
        (hV_bd s hs0) (quasilinearSol A f τ ζ s) (quasilinearSol A f τ η s)).trans
        (mul_le_mul_of_nonneg_left
          (norm_quasilinearSol_sub_le hA.continuousOn hf hc4_1 hu_loc hv_loc hτ hs0 ζ η)
          (hV_nn s hs0))
      have hDy := norm_fderiv_quasilinearSol_le hA.continuousOn hf hc4_1 hu_loc hv_loc hτ hs0 η
      calc _ ≤ ‖fderiv ℝ (f s) (quasilinearSol A f τ ζ s) -
              fderiv ℝ (f s) (quasilinearSol A f τ η s)‖ *
              ‖fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) η‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (V s * (‖ζ - η‖ * Real.exp (∫ r in min s τ..max s τ, ww r))) *
              Real.exp (∫ r in min s τ..max s τ, ww r) :=
            mul_le_mul hDf hDy (norm_nonneg _)
              (mul_nonneg (hV_nn s hs0) (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)))
        _ = V s * (Real.exp (∫ r in min s τ..max s τ, ww r)) ^ 2 * ‖ζ - η‖ := by ring
    have hbase : ‖(greenOp A P Q 0 s).comp ((fderiv ℝ (f s) (quasilinearSol A f τ ζ s)).comp
            (fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) ζ)) -
          (greenOp A P Q 0 s).comp ((fderiv ℝ (f s) (quasilinearSol A f τ η s)).comp
            (fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) η))‖ ≤
        ‖greenOp A P Q 0 s‖ *
          (v s * ‖fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) ζ -
              fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) η‖ +
            V s * (Real.exp (∫ r in min s τ..max s τ, ww r)) ^ 2 * ‖ζ - η‖) := by
      rw [hsplit]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hterm1 hterm2))
          (norm_nonneg _))
    by_cases hsτ : s ≤ τ
    · simp only [B, hsτ, ↓reduceIte]
      obtain ⟨hG_le, hexp_le⟩ := hB_eq_le s ⟨hs0, hsτ⟩
      have hDy_diff := (hCτ s ⟨hs0, hsτ⟩).1 ζ η
      have hsq_le : (Real.exp (∫ r in min s τ..max s τ, ww r)) ^ 2 ≤ Eτ ^ 2 := by
        rw [sq, sq]; exact mul_le_mul hexp_le hexp_le (Real.exp_nonneg _) hEτ_nn
      refine hbase.trans ?_
      calc ‖greenOp A P Q 0 s‖ * _
          ≤ MK * (v s * (Cτ * ‖ζ - η‖) + V s * Eτ ^ 2 * ‖ζ - η‖) :=
            mul_le_mul hG_le
              (add_le_add (mul_le_mul_of_nonneg_left hDy_diff (hf.nonneg_v hs0))
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsq_le (hV_nn s hs0)) (norm_nonneg _)))
              (add_nonneg (mul_nonneg (hf.nonneg_v hs0) (norm_nonneg _))
                (mul_nonneg (mul_nonneg (hV_nn s hs0) (sq_nonneg _)) (norm_nonneg _))) hMK_nn
        _ = MK * (Cτ * v s + Eτ ^ 2 * V s) * ‖ζ - η‖ := by ring
    · simp only [B, hsτ, ↓reduceIte]
      have hτs : τ ≤ s := (not_le.mp hsτ).le
      have hpi0 : 0 ≤ pi τ s := hpi_nn τ hτ s hτs
      have hDy_diff : ‖fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) ζ -
          fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) η‖ ≤ pi τ s * ‖ζ - η‖ :=
        norm_fderiv_sub_le_of_norm_iteratedFDeriv_two_le
          (contDiff_quasilinearSol_state hA.continuousOn hf hc4 hu_loc hv_loc hs0 hτ)
          (hpi_bd τ hτ s hτs) ζ η
      refine hbase.trans ?_
      rw [min_eq_right hτs, max_eq_left hτs]
      calc ‖greenOp A P Q 0 s‖ * _
          ≤ (K s * h s) *
              (v s * (pi τ s * ‖ζ - η‖) + V s * (Real.exp (∫ r in τ..s, ww r)) ^ 2 * ‖ζ - η‖) :=
            mul_le_mul (norm_greenOp_zero_le hc1 hs0)
              (add_le_add (mul_le_mul_of_nonneg_left hDy_diff (hf.nonneg_v hs0)) le_rfl)
              (add_nonneg (mul_nonneg (hf.nonneg_v hs0) (norm_nonneg _))
                (mul_nonneg (mul_nonneg (hV_nn s hs0) (sq_nonneg _)) (norm_nonneg _)))
              (mul_nonneg (hc1.nonneg_K hs0) (hc1.pos_h hs0).le)
        _ = K s * h s * (pi τ s * v s + V s * (Real.exp (∫ r in τ..s, ww r)) ^ 2) * ‖ζ - η‖ := by
            linarith [hpi0]
  · have hnorm_base : ‖auxZSecondDerivIntegrand A P Q f τ η s‖ ≤
        ‖greenOp A P Q 0 s‖ *
          (v s * ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ +
            V s * (Real.exp (∫ r in min s τ..max s τ, ww r)) ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (norm_nonneg _) (add_nonneg (mul_nonneg (hf.nonneg_v hs0) (norm_nonneg _))
          (mul_nonneg (hV_nn s hs0) (sq_nonneg _)))) fun v₀ ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg (norm_nonneg _) (add_nonneg (mul_nonneg (hf.nonneg_v hs0)
          (norm_nonneg _)) (mul_nonneg (hV_nn s hs0) (sq_nonneg _)))) (norm_nonneg _)) fun v₁ ↦ ?_
      rw [auxZSecondDerivIntegrand_apply_apply]
      have h1 : ‖fderiv ℝ (f s) (quasilinearSol A f τ η s)
            (iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η ![v₀, v₁])‖ ≤
          v s * ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ *
            (‖v₀‖ * ‖v₁‖) := by
        calc _ ≤ ‖fderiv ℝ (f s) (quasilinearSol A f τ η s)‖ *
                ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η ![v₀, v₁]‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ v s * (‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ *
                (‖v₀‖ * ‖v₁‖)) := by
              refine mul_le_mul (hf.norm_fderiv_le hs0 _) ?_ (norm_nonneg _) (hf.nonneg_v hs0)
              simpa [Fin.prod_univ_two] using
                (iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η).le_opNorm ![v₀, v₁]
          _ = v s * ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ * (‖v₀‖ * ‖v₁‖) := by
              ring
      have hDy := norm_fderiv_quasilinearSol_le hA.continuousOn hf hc4_1 hu_loc hv_loc hτ hs0 η
      have h2 : ‖iteratedFDeriv ℝ 2 (f s) (quasilinearSol A f τ η s)
            (fun i ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η (![v₀, v₁] i))‖ ≤
          V s * (Real.exp (∫ r in min s τ..max s τ, ww r)) ^ 2 * (‖v₀‖ * ‖v₁‖) := by
        have hprod : (∏ i : Fin 2,
            ‖fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η (![v₀, v₁] i)‖) ≤
            (Real.exp (∫ r in min s τ..max s τ, ww r)) ^ 2 * (‖v₀‖ * ‖v₁‖) := by
          rw [Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have hv0 := (ContinuousLinearMap.le_opNorm _ v₀).trans
            (mul_le_mul_of_nonneg_right hDy (norm_nonneg v₀))
          have hv1 := (ContinuousLinearMap.le_opNorm _ v₁).trans
            (mul_le_mul_of_nonneg_right hDy (norm_nonneg v₁))
          calc _ ≤ (Real.exp (∫ r in min s τ..max s τ, ww r) * ‖v₀‖) *
                  (Real.exp (∫ r in min s τ..max s τ, ww r) * ‖v₁‖) :=
                mul_le_mul hv0 hv1 (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
            _ = (Real.exp (∫ r in min s τ..max s τ, ww r)) ^ 2 * (‖v₀‖ * ‖v₁‖) := by ring
        calc _ ≤ ‖iteratedFDeriv ℝ 2 (f s) (quasilinearSol A f τ η s)‖ *
                ∏ i : Fin 2, ‖fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η (![v₀, v₁] i)‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ ≤ V s * ((Real.exp (∫ r in min s τ..max s τ, ww r)) ^ 2 * (‖v₀‖ * ‖v₁‖)) :=
              mul_le_mul (hV_bd s hs0 _) hprod
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (hV_nn s hs0)
          _ = V s * (Real.exp (∫ r in min s τ..max s τ, ww r)) ^ 2 * (‖v₀‖ * ‖v₁‖) := by ring
      calc _ ≤ ‖greenOp A P Q 0 s‖ *
              (‖fderiv ℝ (f s) (quasilinearSol A f τ η s)
                  (iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η ![v₀, v₁])‖ +
                ‖iteratedFDeriv ℝ 2 (f s) (quasilinearSol A f τ η s)
                  (fun i ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η (![v₀, v₁] i))‖) :=
            ((greenOp A P Q 0 s).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
        _ ≤ ‖greenOp A P Q 0 s‖ *
              (v s * ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ * (‖v₀‖ * ‖v₁‖) +
                V s * (Real.exp (∫ r in min s τ..max s τ, ww r)) ^ 2 * (‖v₀‖ * ‖v₁‖)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) (norm_nonneg _)
        _ = ‖greenOp A P Q 0 s‖ *
              (v s * ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ +
                V s * (Real.exp (∫ r in min s τ..max s τ, ww r)) ^ 2) * ‖v₀‖ * ‖v₁‖ := by ring
    by_cases hsτ : s ≤ τ
    · simp only [B, hsτ, ↓reduceIte]
      obtain ⟨hG_le, hexp_le⟩ := hB_eq_le s ⟨hs0, hsτ⟩
      have hsq_le : (Real.exp (∫ r in min s τ..max s τ, ww r)) ^ 2 ≤ Eτ ^ 2 := by
        rw [sq, sq]; exact mul_le_mul hexp_le hexp_le (Real.exp_nonneg _) hEτ_nn
      refine hnorm_base.trans ?_
      calc ‖greenOp A P Q 0 s‖ * _
          ≤ MK * (v s * Cτ + V s * Eτ ^ 2) :=
            mul_le_mul hG_le
              (add_le_add (mul_le_mul_of_nonneg_left ((hCτ s ⟨hs0, hsτ⟩).2 η) (hf.nonneg_v hs0))
                (mul_le_mul_of_nonneg_left hsq_le (hV_nn s hs0)))
              (add_nonneg (mul_nonneg (hf.nonneg_v hs0) (norm_nonneg _))
                (mul_nonneg (hV_nn s hs0) (sq_nonneg _))) hMK_nn
        _ = MK * (Cτ * v s + Eτ ^ 2 * V s) := by ring
    · simp only [B, hsτ, ↓reduceIte]
      have hτs : τ ≤ s := (not_le.mp hsτ).le
      refine hnorm_base.trans ?_
      rw [min_eq_right hτs, max_eq_left hτs]
      calc ‖greenOp A P Q 0 s‖ * _
          ≤ (K s * h s) * (v s * pi τ s + V s * (Real.exp (∫ r in τ..s, ww r)) ^ 2) :=
            mul_le_mul (norm_greenOp_zero_le hc1 hs0)
              (add_le_add (mul_le_mul_of_nonneg_left (hpi_bd τ hτ s hτs η) (hf.nonneg_v hs0))
                le_rfl)
              (add_nonneg (mul_nonneg (hf.nonneg_v hs0) (norm_nonneg _))
                (mul_nonneg (hV_nn s hs0) (sq_nonneg _)))
              (mul_nonneg (hc1.nonneg_K hs0) (hc1.pos_h hs0).le)
        _ = K s * h s * (pi τ s * v s + V s * (Real.exp (∫ r in τ..s, ww r)) ^ 2) := by ring

/-- Second Fréchet differentiability of `η ↦ z*(0; (τ, η))` under `(c1)`–`(c5)` with `r = 2` and
the second-order integrability condition: gives both Bochner integrability of the differentiated
integrand and `HasFDerivAt` for `η ↦ fderiv ℝ (fun ζ ↦ auxZ A P Q f τ ζ 0) η`. -/
theorem hasFDerivAt_fderiv_auxZ_zero
    (hA : IsUniformlyBoundedNonsingular A M) (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h) (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q) (hc4 : HasSpatialSmoothness f 2)
    (hc5 : HasIntegrableGrowthBound A K h v)
    (hV_nn : ∀ s ≥ 0, 0 ≤ V s) (hV_loc : ∀ b ≥ 0, IntegrableOn V (Icc 0 b))
    (hpi_nn : ∀ τ ≥ 0, ∀ s ≥ τ, 0 ≤ pi τ s)
    (hV_bd : ∀ s ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f s) y‖ ≤ V s)
    (hpi_bd : ∀ τ ≥ 0, ∀ s ≥ τ, ∀ η,
      ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ ≤ pi τ s)
    (h223 : ∀ τ ≥ 0, IntegrableOn
      (fun s ↦ K s * h s *
        (pi τ s * v s + V s * (Real.exp (∫ r in τ..s, (‖A r‖ + v r))) ^ 2)) (Ici τ))
    {τ : ℝ} (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (auxZSecondDerivIntegrand A P Q f τ η) (Ici 0) ∧
      HasFDerivAt (fun ζ ↦ fderiv ℝ (fun z ↦ auxZ A P Q f τ z 0) ζ)
        (-∫ s in Ici 0, auxZSecondDerivIntegrand A P Q f τ η s) η := by
  obtain ⟨hu_loc, hv_loc⟩ := integrableOn_Icc_weights hA hf hc1 hc2 hc3
  have hc4_1 : HasSpatialSmoothness f 1 := hc4.of_le le_rfl (by norm_num)
  let F : EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun ζ s ↦ (greenOp A P Q 0 s).comp
      ((fderiv ℝ (f s) (quasilinearSol A f τ ζ s)).comp
        (fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) ζ))
  have hF_int : ∀ ζ, IntegrableOn (F ζ) (Ici 0) := fun ζ ↦
    (hasFDerivAt_auxZ_zero hA hf hc1 hc2 hc3 hc4_1 hc5 hτ ζ).1
  obtain ⟨B, hB_int, hB_lip, _⟩ := exists_auxZSecondDerivIntegrand_dominator hA hf hc1 hc2 hc3 hc4
    hV_nn hV_loc hpi_nn hV_bd hpi_bd h223 hτ
  have hF'_meas : AEStronglyMeasurable (auxZSecondDerivIntegrand A P Q f τ η)
      (volume.restrict (Ici 0)) :=
    aestronglyMeasurable_auxZSecondDerivIntegrand hA.continuousOn hc1.projectors hf hc4 hu_loc
      hv_loc hτ η
  have hF_lip : ∀ᵐ s ∂volume.restrict (Ici 0), ∀ ζ ∈ univ, ‖F ζ s - F η s‖ ≤ B s * ‖ζ - η‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs ζ _
    exact hB_lip s hs ζ η
  have hF_fd : ∀ᵐ s ∂volume.restrict (Ici 0),
      HasFDerivAt (fun ζ ↦ F ζ s) (auxZSecondDerivIntegrand A P Q f τ η s) η := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hs0 : 0 ≤ s := hs
    have hcd_sol : ContDiff ℝ 2 (fun z ↦ quasilinearSol A f τ z s) :=
      contDiff_quasilinearSol_state hA.continuousOn hf hc4 hu_loc hv_loc hs0 hτ
    have hcd_f : ContDiff ℝ 2 (f s) := hc4.contDiff hs0
    have hd_sol : DifferentiableAt ℝ (fun z ↦ quasilinearSol A f τ z s) η :=
      hcd_sol.differentiable (by norm_num) η
    have hd_sol1 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fun w ↦ quasilinearSol A f τ w s) z) η :=
      (hcd_sol.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiable (by norm_num) η
    have hd_f1 : DifferentiableAt ℝ (fderiv ℝ (f s)) (quasilinearSol A f τ η s) :=
      (hcd_f.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiable (by norm_num) _
    have hcomp := (hd_f1.hasFDerivAt.comp η hd_sol.hasFDerivAt).clm_comp hd_sol1.hasFDerivAt
    have hG := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) (greenOp A P Q 0 s)).hasFDerivAt.comp
      η hcomp
    refine hG.congr_fderiv ?_
    ext v₀ v₁ i
    simp only [auxZSecondDerivIntegrand_def, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, Function.comp_apply,
      add_comm]
  obtain ⟨hF'_int, hfd⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (μ := volume.restrict (Ici 0)) (F := F) (F' := auxZSecondDerivIntegrand A P Q f τ η)
    (bound := B) (s := univ) univ_mem (fun ζ _ ↦ (hF_int ζ).aestronglyMeasurable) (hF_int η)
    hF'_meas hF_lip hB_int hF_fd
  refine ⟨hF'_int, ?_⟩
  have heq : (fun ζ ↦ fderiv ℝ (fun z ↦ auxZ A P Q f τ z 0) ζ) =
      fun ζ ↦ -∫ s in Ici 0, F ζ s :=
    funext fun ζ ↦ fderiv_auxZ_zero hA hf hc1 hc2 hc3 hc4_1 hc5 hτ ζ
  rw [heq]
  exact hfd.neg

/-- Exact curried second Fréchet derivative formula for `η ↦ z*(0; (τ, η))`. -/
theorem fderiv_fderiv_auxZ_zero
    (hA : IsUniformlyBoundedNonsingular A M) (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h) (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q) (hc4 : HasSpatialSmoothness f 2)
    (hc5 : HasIntegrableGrowthBound A K h v)
    (hV_nn : ∀ s ≥ 0, 0 ≤ V s) (hV_loc : ∀ b ≥ 0, IntegrableOn V (Icc 0 b))
    (hpi_nn : ∀ τ ≥ 0, ∀ s ≥ τ, 0 ≤ pi τ s)
    (hV_bd : ∀ s ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f s) y‖ ≤ V s)
    (hpi_bd : ∀ τ ≥ 0, ∀ s ≥ τ, ∀ η,
      ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ ≤ pi τ s)
    (h223 : ∀ τ ≥ 0, IntegrableOn
      (fun s ↦ K s * h s *
        (pi τ s * v s + V s * (Real.exp (∫ r in τ..s, (‖A r‖ + v r))) ^ 2)) (Ici τ))
    {τ : ℝ} (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (fun ζ ↦ auxZ A P Q f τ ζ 0)) η =
      -∫ s in Ici 0, auxZSecondDerivIntegrand A P Q f τ η s :=
  (hasFDerivAt_fderiv_auxZ_zero hA hf hc1 hc2 hc3 hc4 hc5 hV_nn hV_loc hpi_nn hV_bd hpi_bd h223
    hτ η).2.fderiv

/-- Bilinear second-derivative formula for `η ↦ z*(0; (τ, η))` evaluated on `w : Fin 2 → ℝ^d`:
`∂²_η z*(0; (τ, η))(w₀, w₁) =`
`-∫₀^∞ G(0, s) [∂_u f(s, y) (∂²_η y(w₀, w₁)) + ∂²_u f(s, y)(∂_η y w₀, ∂_η y w₁)] ds`. -/
theorem iteratedFDeriv_two_auxZ_zero_apply
    (hA : IsUniformlyBoundedNonsingular A M) (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h) (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q) (hc4 : HasSpatialSmoothness f 2)
    (hc5 : HasIntegrableGrowthBound A K h v)
    (hV_nn : ∀ s ≥ 0, 0 ≤ V s) (hV_loc : ∀ b ≥ 0, IntegrableOn V (Icc 0 b))
    (hpi_nn : ∀ τ ≥ 0, ∀ s ≥ τ, 0 ≤ pi τ s)
    (hV_bd : ∀ s ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f s) y‖ ≤ V s)
    (hpi_bd : ∀ τ ≥ 0, ∀ s ≥ τ, ∀ η,
      ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ ≤ pi τ s)
    (h223 : ∀ τ ≥ 0, IntegrableOn
      (fun s ↦ K s * h s *
        (pi τ s * v s + V s * (Real.exp (∫ r in τ..s, (‖A r‖ + v r))) ^ 2)) (Ici τ))
    {τ : ℝ} (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d))
    (w : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 2 (fun ζ ↦ auxZ A P Q f τ ζ 0) η w =
      -∫ s in Ici 0, greenOp A P Q 0 s
        (fderiv ℝ (f s) (quasilinearSol A f τ η s)
            (iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η w) +
          iteratedFDeriv ℝ 2 (f s) (quasilinearSol A f τ η s)
            (fun i ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η (w i))) := by
  obtain ⟨hint, _⟩ := hasFDerivAt_fderiv_auxZ_zero hA hf hc1 hc2 hc3 hc4 hc5 hV_nn hV_loc hpi_nn
    hV_bd hpi_bd h223 hτ η
  have hint1 : IntegrableOn (fun s ↦ auxZSecondDerivIntegrand A P Q f τ η s (w 0)) (Ici 0) :=
    hint.apply_continuousLinearMap (w 0)
  rw [iteratedFDeriv_two_apply,
    fderiv_fderiv_auxZ_zero hA hf hc1 hc2 hc3 hc4 hc5 hV_nn hV_loc hpi_nn hV_bd hpi_bd h223 hτ η,
    neg_apply, neg_apply,
    ContinuousLinearMap.integral_apply hint (w 0),
    ContinuousLinearMap.integral_apply hint1 (w 1)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
  have hw_eq : ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl
  simpa only [hw_eq] using auxZSecondDerivIntegrand_apply_apply A P Q f τ η s (w 0) (w 1)

/-- Under `(c1)`–`(c5)` with `r = 2` and the second-order bounds and integrability hypothesis,
`η ↦ z*(0; (τ, η))` is of class `C^2` on `ℝ^d` for every `τ ≥ 0`. -/
theorem contDiff_two_auxZ_zero
    (hA : IsUniformlyBoundedNonsingular A M) (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h) (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q) (hc4 : HasSpatialSmoothness f 2)
    (hc5 : HasIntegrableGrowthBound A K h v)
    (hV_nn : ∀ s ≥ 0, 0 ≤ V s) (hV_loc : ∀ b ≥ 0, IntegrableOn V (Icc 0 b))
    (hpi_nn : ∀ τ ≥ 0, ∀ s ≥ τ, 0 ≤ pi τ s)
    (hV_bd : ∀ s ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f s) y‖ ≤ V s)
    (hpi_bd : ∀ τ ≥ 0, ∀ s ≥ τ, ∀ η,
      ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ ≤ pi τ s)
    (h223 : ∀ τ ≥ 0, IntegrableOn
      (fun s ↦ K s * h s *
        (pi τ s * v s + V s * (Real.exp (∫ r in τ..s, (‖A r‖ + v r))) ^ 2)) (Ici τ))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ContDiff ℝ 2 (fun ζ ↦ auxZ A P Q f τ ζ 0) := by
  obtain ⟨hu_loc, hv_loc⟩ := integrableOn_Icc_weights hA hf hc1 hc2 hc3
  have hc4_1 : HasSpatialSmoothness f 1 := hc4.of_le le_rfl (by norm_num)
  have h2_eq : (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 := by norm_num
  rw [h2_eq, contDiff_succ_iff_fderiv]
  refine ⟨fun η ↦ (hasFDerivAt_auxZ_zero hA hf hc1 hc2 hc3 hc4_1 hc5 hτ η).2.differentiableAt,
    by simp, ?_⟩
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun η ↦ (hasFDerivAt_fderiv_auxZ_zero hA hf hc1 hc2 hc3 hc4 hc5 hV_nn hV_loc hpi_nn
    hV_bd hpi_bd h223 hτ η).2.differentiableAt, ?_⟩
  have hfd2_eq : fderiv ℝ (fderiv ℝ (fun ζ ↦ auxZ A P Q f τ ζ 0)) =
      fun η ↦ -∫ s in Ici 0, auxZSecondDerivIntegrand A P Q f τ η s :=
    funext fun η ↦ fderiv_fderiv_auxZ_zero hA hf hc1 hc2 hc3 hc4 hc5 hV_nn hV_loc hpi_nn hV_bd
      hpi_bd h223 hτ η
  obtain ⟨B, hB_int, _, hB_norm⟩ := exists_auxZSecondDerivIntegrand_dominator hA hf hc1 hc2 hc3 hc4
    hV_nn hV_loc hpi_nn hV_bd hpi_bd h223 hτ
  rw [hfd2_eq]
  refine Continuous.neg (MeasureTheory.continuous_of_dominated
    (fun η ↦ aestronglyMeasurable_auxZSecondDerivIntegrand hA.continuousOn hc1.projectors hf hc4
      hu_loc hv_loc hτ η)
    (fun η ↦ ?_) hB_int ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact hB_norm s hs η
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hs0 : 0 ≤ s := hs
    let E := EuclideanSpace ℝ (Fin d)
    let compL := ContinuousLinearMap.compL ℝ E E E
    have hcd_sol : ContDiff ℝ 2 (fun z ↦ quasilinearSol A f τ z s) :=
      contDiff_quasilinearSol_state hA.continuousOn hf hc4 hu_loc hv_loc hs0 hτ
    have hcd_f : ContDiff ℝ 2 (f s) := hc4.contDiff hs0
    have hc_Df : Continuous (fun η ↦ fderiv ℝ (f s) (quasilinearSol A f τ η s)) :=
      (hcd_f.continuous_fderiv (by norm_num)).comp hcd_sol.continuous
    have hc_D2f : Continuous (fun η ↦ fderiv ℝ (fderiv ℝ (f s)) (quasilinearSol A f τ η s)) :=
      ((hcd_f.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).continuous_fderiv
        (by norm_num)).comp hcd_sol.continuous
    have hc_Dy : Continuous (fun η ↦ fderiv ℝ (fun z ↦ quasilinearSol A f τ z s) η) :=
      hcd_sol.continuous_fderiv (by norm_num)
    have hc_D2y : Continuous
        (fun η ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ quasilinearSol A f τ w s) z) η) :=
      (hcd_sol.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).continuous_fderiv (by norm_num)
    exact continuous_const.clm_comp
      (((compL.continuous.comp hc_Df).clm_comp hc_D2y).add
        ((compL.flip.continuous.comp hc_Dy).clm_comp (hc_D2f.clm_comp hc_Dy)))

/-! ### 3. Global `C^2` Diffeomorphism Property of `G` and `H` and `C^2`-Topological Equivalence -/

/-- Under `(c1)`–`(c5)` with `r = 2` and the second-order integrability condition, the backward
conjugacy `η ↦ G(τ, η)` is of class `C^2` on `ℝ^d` for every `τ ≥ 0`. -/
theorem contDiff_two_backwardConj
    (hA : IsUniformlyBoundedNonsingular A M) (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h) (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q) (hc4 : HasSpatialSmoothness f 2)
    (hc5 : HasIntegrableGrowthBound A K h v)
    (hV_nn : ∀ s ≥ 0, 0 ≤ V s) (hV_loc : ∀ b ≥ 0, IntegrableOn V (Icc 0 b))
    (hpi_nn : ∀ τ ≥ 0, ∀ s ≥ τ, 0 ≤ pi τ s)
    (hV_bd : ∀ s ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f s) y‖ ≤ V s)
    (hpi_bd : ∀ τ ≥ 0, ∀ s ≥ τ, ∀ η,
      ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ ≤ pi τ s)
    (h223 : ∀ τ ≥ 0, IntegrableOn
      (fun s ↦ K s * h s *
        (pi τ s * v s + V s * (Real.exp (∫ r in τ..s, (‖A r‖ + v r))) ^ 2)) (Ici τ))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ContDiff ℝ 2 (backwardConj A P Q f τ) := by
  obtain ⟨hu_loc, hv_loc⟩ := integrableOn_Icc_weights hA hf hc1 hc2 hc3
  have heq : backwardConj A P Q f τ =
      fun η ↦ transitionOp A τ 0 (quasilinearSol A f τ η 0 + auxZ A P Q f τ η 0) :=
    funext (backwardConj_eq_transitionOp_zero hA.continuousOn hc1.projectors hc2 hf hv_loc hτ)
  rw [heq]
  exact (transitionOp A τ 0).contDiff.comp
    ((contDiff_quasilinearSol_state hA.continuousOn hf hc4 hu_loc hv_loc le_rfl hτ).add
      (contDiff_two_auxZ_zero hA hf hc1 hc2 hc3 hc4 hc5 hV_nn hV_loc hpi_nn hV_bd hpi_bd h223 hτ))

/-- Under `(c1)`–`(c5)` with `r = 2` and the second-order integrability condition, `η ↦ G(τ, η)` is
a global `C^2` diffeomorphism of `ℝ^d` for every `τ ≥ 0`. -/
theorem isContDiffDiffeomorph_two_backwardConj
    (hA : IsUniformlyBoundedNonsingular A M) (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h) (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q) (hc4 : HasSpatialSmoothness f 2)
    (hc5 : HasIntegrableGrowthBound A K h v)
    (hV_nn : ∀ s ≥ 0, 0 ≤ V s) (hV_loc : ∀ b ≥ 0, IntegrableOn V (Icc 0 b))
    (hpi_nn : ∀ τ ≥ 0, ∀ s ≥ τ, 0 ≤ pi τ s)
    (hV_bd : ∀ s ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f s) y‖ ≤ V s)
    (hpi_bd : ∀ τ ≥ 0, ∀ s ≥ τ, ∀ η,
      ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ ≤ pi τ s)
    (h223 : ∀ τ ≥ 0, IntegrableOn
      (fun s ↦ K s * h s *
        (pi τ s * v s + V s * (Real.exp (∫ r in τ..s, (‖A r‖ + v r))) ^ 2)) (Ici τ))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    IsContDiffDiffeomorph ℝ 2 (backwardConj A P Q f τ) := by
  have hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b) := fun _ hb ↦
    integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hr ↦ hf.nonneg_v hr) hc3.hasBoundedGreenIntegral hb
  have hc4_1 : HasSpatialSmoothness f 1 := hc4.of_le le_rfl (by norm_num)
  let e := (forwardConjHomeomorph hA.continuousOn hc1.projectors hc2 hc3 hf hv_loc hτ).symm
  have he_eq : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      backwardConj A P Q f τ :=
    funext (forwardConjHomeomorph_symm_apply hA.continuousOn hc1.projectors hc2 hc3 hf hv_loc hτ)
  have he_cd : ContDiff ℝ 2 e := he_eq.symm ▸
    contDiff_two_backwardConj hA hf hc1 hc2 hc3 hc4 hc5 hV_nn hV_loc hpi_nn hV_bd hpi_bd h223 hτ
  have he_inv : ∀ η, (fderiv ℝ e η).IsInvertible := fun η ↦ by
    rw [he_eq]
    exact isInvertible_fderiv_backwardConj hA hf hc1 hc2 hc3 hc4_1 hc5 hτ η
  exact he_eq ▸ e.isContDiffDiffeomorph_of_isInvertible_fderiv he_cd he_inv

/-- Under `(c1)`–`(c5)` with `r = 2` and the second-order integrability condition, `ξ ↦ H(τ, ξ)` is
a global `C^2` diffeomorphism of `ℝ^d` for every `τ ≥ 0`. -/
theorem isContDiffDiffeomorph_two_forwardConj
    (hA : IsUniformlyBoundedNonsingular A M) (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h) (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q) (hc4 : HasSpatialSmoothness f 2)
    (hc5 : HasIntegrableGrowthBound A K h v)
    (hV_nn : ∀ s ≥ 0, 0 ≤ V s) (hV_loc : ∀ b ≥ 0, IntegrableOn V (Icc 0 b))
    (hpi_nn : ∀ τ ≥ 0, ∀ s ≥ τ, 0 ≤ pi τ s)
    (hV_bd : ∀ s ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f s) y‖ ≤ V s)
    (hpi_bd : ∀ τ ≥ 0, ∀ s ≥ τ, ∀ η,
      ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ ≤ pi τ s)
    (h223 : ∀ τ ≥ 0, IntegrableOn
      (fun s ↦ K s * h s *
        (pi τ s * v s + V s * (Real.exp (∫ r in τ..s, (‖A r‖ + v r))) ^ 2)) (Ici τ))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    IsContDiffDiffeomorph ℝ 2 (forwardConj A P Q f τ) := by
  have hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b) := fun _ hb ↦
    integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hr ↦ hf.nonneg_v hr) hc3.hasBoundedGreenIntegral hb
  exact (isContDiffDiffeomorph_two_backwardConj hA hf hc1 hc2 hc3 hc4 hc5 hV_nn hV_loc hpi_nn
    hV_bd hpi_bd h223 hτ).symm
    (forwardConj_backwardConj hA.continuousOn hc1.projectors hc2 hc3 hf hv_loc hτ)
    (backwardConj_forwardConj hA.continuousOn hc1.projectors hc2 hc3 hf hv_loc hτ)

/-- Under `(c1)`–`(c5)` with `r = 2` and the second-order integrability condition, the explicit
conjugacy `forwardConj A P Q f` witnesses `C^2`-topological equivalence on `[0, ∞)`. -/
theorem isContDiffTopologicallyEquivalentWith_two_forwardConj
    (hA : IsUniformlyBoundedNonsingular A M) (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h) (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q) (hc4 : HasSpatialSmoothness f 2)
    (hc5 : HasIntegrableGrowthBound A K h v)
    (hV_nn : ∀ s ≥ 0, 0 ≤ V s) (hV_loc : ∀ b ≥ 0, IntegrableOn V (Icc 0 b))
    (hpi_nn : ∀ τ ≥ 0, ∀ s ≥ τ, 0 ≤ pi τ s)
    (hV_bd : ∀ s ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f s) y‖ ≤ V s)
    (hpi_bd : ∀ τ ≥ 0, ∀ s ≥ τ, ∀ η,
      ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ ≤ pi τ s)
    (h223 : ∀ τ ≥ 0, IntegrableOn
      (fun s ↦ K s * h s *
        (pi τ s * v s + V s * (Real.exp (∫ r in τ..s, (‖A r‖ + v r))) ^ 2)) (Ici τ)) :
    IsContDiffTopologicallyEquivalentWith A f 2 (forwardConj A P Q f) := by
  have hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b) := fun _ hb ↦
    integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hr ↦ hf.nonneg_v hr) hc3.hasBoundedGreenIntegral hb
  exact ⟨by norm_num,
    isTopologicallyEquivalentWith_forwardConj hA.continuousOn hc1.projectors hc2 hc3 hf hv_loc,
    fun t ht ↦ isContDiffDiffeomorph_two_forwardConj hA hf hc1 hc2 hc3 hc4 hc5 hV_nn hV_loc hpi_nn
      hV_bd hpi_bd h223 ht⟩

/-- Under `(c1)`–`(c5)` with `r = 2` and the second-order bounds and integrability hypothesis,
`x' = A(t) x` and `y' = A(t) y + f(t, y)` are `C^2`-topologically equivalent on `[0, ∞)`. -/
theorem isContDiffTopologicallyEquivalentOn_two
    (hA : IsUniformlyBoundedNonsingular A M) (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h) (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q v q) (hc4 : HasSpatialSmoothness f 2)
    (hc5 : HasIntegrableGrowthBound A K h v)
    (hV_nn : ∀ s ≥ 0, 0 ≤ V s) (hV_loc : ∀ b ≥ 0, IntegrableOn V (Icc 0 b))
    (hpi_nn : ∀ τ ≥ 0, ∀ s ≥ τ, 0 ≤ pi τ s)
    (hV_bd : ∀ s ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f s) y‖ ≤ V s)
    (hpi_bd : ∀ τ ≥ 0, ∀ s ≥ τ, ∀ η,
      ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ ≤ pi τ s)
    (h223 : ∀ τ ≥ 0, IntegrableOn
      (fun s ↦ K s * h s *
        (pi τ s * v s + V s * (Real.exp (∫ r in τ..s, (‖A r‖ + v r))) ^ 2)) (Ici τ)) :
    IsContDiffTopologicallyEquivalentOn A f 2 :=
  ⟨forwardConj A P Q f,
    isContDiffTopologicallyEquivalentWith_two_forwardConj hA hf hc1 hc2 hc3 hc4 hc5 hV_nn hV_loc
      hpi_nn hV_bd hpi_bd h223⟩

end WithSecondOrderBounds

end AuxZZeroSecondOrder

end Papers.arxiv_2107_06745

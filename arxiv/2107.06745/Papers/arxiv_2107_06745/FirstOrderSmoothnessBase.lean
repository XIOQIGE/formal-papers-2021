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

public import PaperLib.Analysis.Calculus.GlobalInverse.Basic
public import Papers.arxiv_2107_06745.TopologicalEquivalence

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.arxiv_2107_06745.QuasilinearVariational

/-!
# First-Order Smoothness of Nonautonomous Topological Equivalence

This module formalizes `C^r`-topological equivalence on `[0, ∞)` and proves that under standing
conditions `(c1)`–`(c5)` with spatial regularity `r = 1`, the canonical conjugacies `G(τ, ·)` and
`H(τ, ·)` are global `C^1` diffeomorphisms of `ℝ^d` for every `τ ≥ 0`.

## Main declarations

- `Papers.«arxiv-2107.06745».IsContDiffTopologicallyEquivalentWith`,
  `Papers.«arxiv-2107.06745».IsContDiffTopologicallyEquivalentOn`:
  `C^r`-topological equivalence of `x' = A(t) x` and `y' = A(t) y + f(t, y)` on `[0, ∞)`.
- `Papers.«arxiv-2107.06745».hasFDerivAt_auxZ_zero`,
  `Papers.«arxiv-2107.06745».fderiv_auxZ_zero`,
  `Papers.«arxiv-2107.06745».fderiv_auxZ_zero_apply`,
  `Papers.«arxiv-2107.06745».contDiff_one_auxZ_zero`:
  differentiation under the improper Green integral for `η ↦ z*(0; (τ, η))` and `C^1` regularity.
- `Papers.«arxiv-2107.06745».fderiv_quasilinearSol_eq_duhamel_zero`,
  `Papers.«arxiv-2107.06745».variational_green_split`,
  `Papers.«arxiv-2107.06745».variational_zero_of_P_zero`,
  `Papers.«arxiv-2107.06745».variational_zero_of_P_ne_zero`:
  Duhamel variational equation and Green-splitting uniqueness for `z(t) = ∂_η y(t, τ, η) u₀`.

## Source correspondence

Corresponds to Section 4 (Definition 4.1, Lemma 4.2, Corollary 4.3, and variational uniqueness
for Theorem 4.4, lines 373–496) of `main.tex` (`arXiv:2107.06745v1`):
- Definition 4.1 (lines 380–382):
  `Papers.«arxiv-2107.06745».IsContDiffTopologicallyEquivalentWith`,
  `Papers.«arxiv-2107.06745».IsContDiffTopologicallyEquivalentOn`.
- Lemma 4.2 (`\label{168}`, lines 385–478):
  `Papers.«arxiv-2107.06745».contDiff_one_auxZ_zero` (note: in `TopologicalEquivalence.lean`,
  `auxZ` denotes `-∫₀^∞ G(t, s) f(s, y(s, τ, η)) ds`, which is written `w*` in `\label{166}`).
- Corollary 4.3 (`\label{220}`, lines 480–483):
  `Papers.«arxiv-2107.06745».hasFDerivAt_auxZ_zero`,
  `Papers.«arxiv-2107.06745».fderiv_auxZ_zero`,
  `Papers.«arxiv-2107.06745».fderiv_auxZ_zero_apply`.
- Theorem 4.4 (`\label{225}`, variational uniqueness helpers, lines 485–496):
  `Papers.«arxiv-2107.06745».fderiv_quasilinearSol_eq_duhamel_zero`,
  `Papers.«arxiv-2107.06745».variational_green_split`,
  `Papers.«arxiv-2107.06745».variational_zero_of_P_zero`,
  `Papers.«arxiv-2107.06745».variational_zero_of_P_ne_zero`.

## Formalization Notes

- In Lemma 4.2 (`\label{168}`, `main.tex` lines 385–478), the proof establishes Fréchet
  differentiability of `η ↦ w*(0; (τ, η))` via dominated convergence; continuity of this Fréchet
  derivative in `η` (needed for the `C^1` conclusion) follows by dominated convergence with the
  same `η`-independent integrable bound and is proved explicitly in `contDiff_one_auxZ_zero`.
- In Theorem 4.4 (`\label{225}`, `main.tex` lines 493–495), Plastock's global inverse theorem
  requires pointwise invertibility of `(∂G/∂η)(τ, η)`. The Duhamel and Green-splitting uniqueness
  theorems proved here establish injectivity of `(∂G/∂η)(τ, η)` in `FirstOrderSmoothness.lean`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2107_06745

/-! ### 1. `C^r`-Topological Equivalence on `[0, ∞)` -/

section ContDiffTopologicalEquivalenceDef

/-- Systems `x' = A(t) x` and `y' = A(t) y + f(t, y)` are `C^r`-topologically equivalent on `[0, ∞)`
with conjugacy `H` if `1 ≤ r`, `H` witnesses `[0, ∞)`-topological equivalence, and `u ↦ H(t, u)` is
a global `C^r` diffeomorphism of `ℝ^d` for every `t ≥ 0`. -/
def IsContDiffTopologicallyEquivalentWith {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (r : ℕ)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  1 ≤ r ∧ IsTopologicallyEquivalentWith A f (Ici 0) H ∧
    ∀ t ≥ 0, IsContDiffDiffeomorph ℝ r (H t)

lemma isContDiffTopologicallyEquivalentWith_def {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (r : ℕ)
    (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsContDiffTopologicallyEquivalentWith A f r H =
      (1 ≤ r ∧ IsTopologicallyEquivalentWith A f (Ici 0) H ∧
        ∀ t ≥ 0, IsContDiffDiffeomorph ℝ r (H t)) := rfl

@[simp, grind =]
lemma isContDiffTopologicallyEquivalentWith_iff {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {r : ℕ} {H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsContDiffTopologicallyEquivalentWith A f r H ↔
      1 ≤ r ∧ IsTopologicallyEquivalentWith A f (Ici 0) H ∧
        ∀ t ≥ 0, IsContDiffDiffeomorph ℝ r (H t) := Iff.rfl

/-- Systems `x' = A(t) x` and `y' = A(t) y + f(t, y)` are `C^r`-topologically equivalent on `[0, ∞)`
if there exists a conjugacy `H` satisfying `IsContDiffTopologicallyEquivalentWith A f r H`. -/
def IsContDiffTopologicallyEquivalentOn {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (r : ℕ) : Prop :=
  ∃ H, IsContDiffTopologicallyEquivalentWith A f r H

lemma isContDiffTopologicallyEquivalentOn_def {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (r : ℕ) :
    IsContDiffTopologicallyEquivalentOn A f r =
      ∃ H, IsContDiffTopologicallyEquivalentWith A f r H := rfl

@[simp, grind =]
lemma isContDiffTopologicallyEquivalentOn_iff {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {r : ℕ} :
    IsContDiffTopologicallyEquivalentOn A f r ↔
      ∃ H, IsContDiffTopologicallyEquivalentWith A f r H := Iff.rfl

end ContDiffTopologicalEquivalenceDef

/-! ### 2. Differentiability and `C^1` Regularity of `η ↦ z*(0; (τ, η))` -/

section AuxZZeroRegularity

private lemma continuousOn_primitive_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → E} (hw_loc : ∀ b ≥ 0, IntegrableOn w (Icc 0 b)) :
    ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, w r) (Ici 0) := by
  intro s hs
  have hb : (0 : ℝ) ≤ s + 1 := by linarith [show (0 : ℝ) ≤ s from hs]
  have hw_uIcc : IntegrableOn w (uIcc 0 (s + 1)) := by
    rw [uIcc_of_le hb]
    exact hw_loc (s + 1) hb
  have hc : ContinuousOn (fun r ↦ ∫ q in (0 : ℝ)..r, w q) (Icc 0 (s + 1)) := by
    simpa only [uIcc_of_le hb] using intervalIntegral.continuousOn_primitive_interval hw_uIcc
  have hmem : Icc 0 (s + 1) ∈ 𝓝[Ici (0 : ℝ)] s := by
    rcases (show (0 : ℝ) ≤ s from hs).eq_or_lt with rfl | hpos
    · exact Icc_mem_nhdsGE (by norm_num)
    · exact nhdsWithin_le_nhds (Icc_mem_nhds hpos (by linarith))
  exact (hc s ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin hmem

private lemma continuousOn_exp_min_max_integral {w : ℝ → ℝ}
    (hw_nn : ∀ r ≥ 0, 0 ≤ w r)
    (hw_loc : ∀ b ≥ 0, IntegrableOn w (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun s ↦ Real.exp (∫ r in min s τ..max s τ, w r)) (Ici 0) := by
  let P₀ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, w r
  have hP₀ : ContinuousOn P₀ (Ici 0) := continuousOn_primitive_Ici hw_loc
  have heq : EqOn (fun s ↦ ∫ r in min s τ..max s τ, w r)
      (fun s ↦ |P₀ s - P₀ τ|) (Ici 0) := by
    intro s hs
    have hs0 : 0 ≤ s := hs
    have hint_0s : IntervalIntegrable w volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs0).mpr (hw_loc s hs0)
    have hint_0τ : IntervalIntegrable w volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ).mpr (hw_loc τ hτ)
    rcases le_total s τ with hsτ | hτs
    · have hint_sτ : IntervalIntegrable w volume s τ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hsτ).mpr
          ((hw_loc τ hτ).mono_set (Icc_subset_Icc_left hs0))
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint_0s hint_sτ
      have hnn : 0 ≤ ∫ r in s..τ, w r :=
        intervalIntegral.integral_nonneg hsτ fun r hr ↦ hw_nn r (hs0.trans hr.1)
      dsimp only [P₀]
      rw [min_eq_left hsτ, max_eq_right hsτ,
        show (∫ r in (0 : ℝ)..s, w r) - (∫ r in (0 : ℝ)..τ, w r) = -(∫ r in s..τ, w r) by
          linarith [hadd],
        abs_neg, abs_of_nonneg hnn]
    · have hint_τs : IntervalIntegrable w volume τ s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hτs).mpr
          ((hw_loc s hs0).mono_set (Icc_subset_Icc_left hτ))
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint_0τ hint_τs
      have hnn : 0 ≤ ∫ r in τ..s, w r :=
        intervalIntegral.integral_nonneg hτs fun r hr ↦ hw_nn r (hτ.trans hr.1)
      dsimp only [P₀]
      rw [min_eq_right hτs, max_eq_left hτs,
        show (∫ r in (0 : ℝ)..s, w r) - (∫ r in (0 : ℝ)..τ, w r) = ∫ r in τ..s, w r by
          linarith [hadd],
        abs_of_nonneg hnn]
  exact Real.continuous_exp.comp_continuousOn ((hP₀.sub continuousOn_const).abs.congr heq)

private lemma integrableOn_auxZ_zero_dominator {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v K h : ℝ → ℝ} {q : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc3 : HasContractiveGreenIntegral A P Q v q)
    (hc5 : HasIntegrableGrowthBound A K h v)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    IntegrableOn
      (fun s ↦ ‖greenOp A P Q 0 s‖ * v s *
        Real.exp (∫ r in min s τ..max s τ, (‖A r‖ + v r))) (Ici 0) := by
  have hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b) := fun _ hb ↦
    integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hs ↦ hf.nonneg_v hs) hc3.hasBoundedGreenIntegral hb
  let w : ℝ → ℝ := fun r ↦ ‖A r‖ + v r
  have hw_nn : ∀ r ≥ 0, 0 ≤ w r := fun r hr ↦ add_nonneg (norm_nonneg _) (hf.nonneg_v hr)
  have hw_loc : ∀ b ≥ 0, IntegrableOn w (Icc 0 b) := fun b hb ↦
    (hA.continuousOn.mono Icc_subset_Ici_self).norm.integrableOn_Icc.add (hv_loc b hb)
  have hGv_int : IntegrableOn (fun s ↦ ‖greenOp A P Q 0 s‖ * v s) (Ici 0) :=
    ((hasContractiveGreenIntegral_iff_greenOp.mp hc3).2 0 le_rfl).1
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (∫ r in min s τ..max s τ, w r)) (Ici 0) :=
    continuousOn_exp_min_max_integral hw_nn hw_loc hτ
  have hmeas : AEStronglyMeasurable
      (fun s ↦ ‖greenOp A P Q 0 s‖ * v s * Real.exp (∫ r in min s τ..max s τ, w r))
      (volume.restrict (Ici 0)) :=
    hGv_int.aestronglyMeasurable.mul (hexp_cont.aestronglyMeasurable measurableSet_Ici)
  rw [← Icc_union_Ioi_eq_Ici hτ, integrableOn_union]
  refine ⟨?_, ?_⟩
  · set Cτ := Real.exp (∫ r in Icc 0 τ, w r)
    refine ((hGv_int.mono_set Icc_subset_Ici_self).mul_const Cτ).mono'
      (hmeas.mono_set Icc_subset_Ici_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hnn : 0 ≤ ‖greenOp A P Q 0 s‖ * v s :=
      mul_nonneg (norm_nonneg _) (hf.nonneg_v hs.1)
    rw [Real.norm_of_nonneg (mul_nonneg hnn (Real.exp_nonneg _))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hnn
    rw [min_eq_left hs.2, max_eq_right hs.2, intervalIntegral.integral_of_le hs.2]
    exact setIntegral_mono_set (hw_loc τ hτ)
      (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦ hw_nn r hr.1)
      (Eventually.of_forall fun _ hr ↦ Icc_subset_Icc_left hs.1 (Ioc_subset_Icc_self hr))
  · have hc5_int : IntegrableOn
        (fun s ↦ K s * h s * v s * Real.exp (∫ r in τ..s, w r)) (Ici τ) :=
      (hasIntegrableGrowthBound_iff.mp hc5) τ hτ
    refine (hc5_int.mono_set Ioi_subset_Ici_self).mono'
      (hmeas.mono_set fun _ hs ↦ hτ.trans hs.le) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := hτ.trans hs.le
    have hnn : 0 ≤ ‖greenOp A P Q 0 s‖ * v s := mul_nonneg (norm_nonneg _) (hf.nonneg_v hs0)
    rw [Real.norm_of_nonneg (mul_nonneg hnn (Real.exp_nonneg _)),
      min_eq_right hs.le, max_eq_left hs.le]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (norm_greenOp_zero_le hc1 hs0) (hf.nonneg_v hs0))
      (Real.exp_nonneg _)

private lemma aestronglyMeasurable_auxZ_zero_fderiv_integrand {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc4 : HasSpatialSmoothness f 1)
    (hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b))
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) (η : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable
      (fun s ↦ (greenOp A P Q 0 s).comp
        ((fderiv ℝ (f s) (quasilinearSol A f τ η s)).comp
          (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η)))
      (volume.restrict (Ici 0)) := by
  have hm_G : AEStronglyMeasurable (fun s ↦ greenOp A P Q 0 s) (volume.restrict (Ici 0)) :=
    aestronglyMeasurable_greenOp_snd hA hPQ 0
  have hy_cont : ContinuousOn (quasilinearSol A f τ η) (Ioi 0) := fun s hs ↦
    (hasDerivAt_quasilinearSol hA hf hc4 hu_loc hv_loc hτ hs η).continuousAt.continuousWithinAt
  have hB_cont : ContinuousOn
      (fun s ↦ fderiv ℝ (f s) (quasilinearSol A f τ η s)) (Ioi 0) :=
    hc4.continuousOn_fderiv.comp (continuousOn_id.prodMk hy_cont)
      fun s (hs : 0 < s) ↦ ⟨hs.le, mem_univ _⟩
  have hdy_cont : ContinuousOn
      (fun s ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η) (Ioi 0) := fun s hs ↦
    (hasDerivAt_fderiv_quasilinearSol hA hf hc4 hu_loc hv_loc hτ hs
      η).continuousAt.continuousWithinAt
  have hm_R : AEStronglyMeasurable
      (fun s ↦ (fderiv ℝ (f s) (quasilinearSol A f τ η s)).comp
        (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η))
      (volume.restrict (Ici 0)) := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact (hB_cont.clm_comp hdy_cont).aestronglyMeasurable measurableSet_Ioi
  exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d))).continuous₂.comp_aestronglyMeasurable (hm_G.prodMk hm_R)

/-- Under `(c1)`–`(c5)` with `r = 1`, `η ↦ z*(0; (τ, η))` is Fréchet differentiable at every
`η ∈ ℝ^d` with derivative `-∫₀^∞ G(0, s) ∂_u f(s, y(s, τ, η)) ∂_η y(s, τ, η) ds`. -/
theorem hasFDerivAt_auxZ_zero {d : ℕ}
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
    IntegrableOn
      (fun s ↦ (greenOp A P Q 0 s).comp
        ((fderiv ℝ (f s) (quasilinearSol A f τ η s)).comp
          (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η))) (Ici 0) ∧
    HasFDerivAt (fun ζ ↦ auxZ A P Q f τ ζ 0)
      (-∫ s in Ici 0, (greenOp A P Q 0 s).comp
        ((fderiv ℝ (f s) (quasilinearSol A f τ η s)).comp
          (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η))) η := by
  have hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b) := fun _ hb ↦
    integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hs ↦ hf.nonneg_u hs) hc2 hb
  have hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b) := fun _ hb ↦
    integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hs ↦ hf.nonneg_v hs) hc3.hasBoundedGreenIntegral hb
  let F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun ζ s ↦ greenOp A P Q 0 s (f s (quasilinearSol A f τ ζ s))
  let F' : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun s ↦ (greenOp A P Q 0 s).comp
      ((fderiv ℝ (f s) (quasilinearSol A f τ η s)).comp
        (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η))
  let B : ℝ → ℝ := fun s ↦
    ‖greenOp A P Q 0 s‖ * v s * Real.exp (∫ r in min s τ..max s τ, (‖A r‖ + v r))
  have hF_int : ∀ ζ, IntegrableOn (F ζ) (Ici 0) := fun ζ ↦ by
    refine integrableOn_greenOp_apply hA.continuousOn hc1.projectors hc2 ?_
      (fun s hs ↦ hf.norm_le hs _) le_rfl
    have hy_c : ContinuousOn (quasilinearSol A f τ ζ) (Ici 0) := fun s hs ↦
      (hasDerivWithinAt_quasilinearSol hA.continuousOn hf hc4 hu_loc hv_loc hτ hs
        ζ).continuousWithinAt
    exact hf.continuousOn.comp (continuousOn_id.prodMk hy_c) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hF'_meas : AEStronglyMeasurable F' (volume.restrict (Ici 0)) :=
    aestronglyMeasurable_auxZ_zero_fderiv_integrand hA.continuousOn hc1.projectors
      hf hc4 hu_loc hv_loc hτ η
  have hB_int : IntegrableOn B (Ici 0) :=
    integrableOn_auxZ_zero_dominator hA hf hc1 hc3 hc5 hτ
  have hF_lip : ∀ᵐ s ∂volume.restrict (Ici 0), ∀ ζ ∈ univ,
      ‖F ζ s - F η s‖ ≤ B s * ‖ζ - η‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs ζ _
    have hs0 : 0 ≤ s := hs
    calc ‖F ζ s - F η s‖
        = ‖greenOp A P Q 0 s
            (f s (quasilinearSol A f τ ζ s) - f s (quasilinearSol A f τ η s))‖ := by
            dsimp only [F]; rw [← map_sub]
      _ ≤ ‖greenOp A P Q 0 s‖ *
            ‖f s (quasilinearSol A f τ ζ s) - f s (quasilinearSol A f τ η s)‖ :=
          (greenOp A P Q 0 s).le_opNorm _
      _ ≤ ‖greenOp A P Q 0 s‖ * (v s * ‖quasilinearSol A f τ ζ s - quasilinearSol A f τ η s‖) :=
          mul_le_mul_of_nonneg_left (hf.norm_sub_le hs0 _ _) (norm_nonneg _)
      _ ≤ ‖greenOp A P Q 0 s‖ *
            (v s * (‖ζ - η‖ * Real.exp (∫ r in min s τ..max s τ, (‖A r‖ + v r)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (norm_quasilinearSol_sub_le hA.continuousOn hf hc4 hu_loc hv_loc hτ hs0 ζ η)
              (hf.nonneg_v hs0))
            (norm_nonneg _)
      _ = B s * ‖ζ - η‖ := by dsimp only [B]; ring
  have hF_fd : ∀ᵐ s ∂volume.restrict (Ici 0), HasFDerivAt (fun ζ ↦ F ζ s) (F' s) η := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hs0 : 0 ≤ s := hs
    have hsol_d : DifferentiableAt ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η :=
      (contDiff_quasilinearSol_state hA.continuousOn hf hc4 hu_loc hv_loc hs0 hτ).differentiable
        one_ne_zero η
    have hf_d : DifferentiableAt ℝ (f s) (quasilinearSol A f τ η s) :=
      (hc4.contDiff hs0).differentiable one_ne_zero _
    exact (greenOp A P Q 0 s).hasFDerivAt.comp η (hf_d.hasFDerivAt.comp η hsol_d.hasFDerivAt)
  obtain ⟨hF'_int, hfd⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (μ := volume.restrict (Ici 0)) (F := F) (F' := F') (bound := B)
    (s := univ) univ_mem (fun ζ _ ↦ (hF_int ζ).aestronglyMeasurable)
    (hF_int η) hF'_meas hF_lip hB_int hF_fd
  refine ⟨hF'_int, ?_⟩
  have heq : (fun ζ ↦ auxZ A P Q f τ ζ 0) = fun ζ ↦ -∫ s in Ici 0, F ζ s :=
    funext fun ζ ↦ auxZ_def A P Q f τ ζ 0
  rw [heq]
  exact hfd.neg

/-- Exact Fréchet derivative formula for `η ↦ z*(0; (τ, η))` under `(c1)`–`(c5)` with `r = 1`. -/
theorem fderiv_auxZ_zero {d : ℕ}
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
    fderiv ℝ (fun ζ ↦ auxZ A P Q f τ ζ 0) η =
      -∫ s in Ici 0, (greenOp A P Q 0 s).comp
        ((fderiv ℝ (f s) (quasilinearSol A f τ η s)).comp
          (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η)) :=
  (hasFDerivAt_auxZ_zero hA hf hc1 hc2 hc3 hc4 hc5 hτ η).2.fderiv

/-- Directional form of Corollary 4.3 (`\label{220}`): evaluating `∂_η z*(0; (τ, η))` at `u₀`. -/
theorem fderiv_auxZ_zero_apply {d : ℕ}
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
    {τ : ℝ} (hτ : 0 ≤ τ) (η u₀ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun ζ ↦ auxZ A P Q f τ ζ 0) η u₀ =
      -∫ s in Ici 0, greenOp A P Q 0 s
        (fderiv ℝ (f s) (quasilinearSol A f τ η s)
          (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η u₀)) := by
  obtain ⟨hint, _⟩ := hasFDerivAt_auxZ_zero hA hf hc1 hc2 hc3 hc4 hc5 hτ η
  rw [fderiv_auxZ_zero hA hf hc1 hc2 hc3 hc4 hc5 hτ η, neg_apply,
    ContinuousLinearMap.integral_apply hint u₀]
  rfl

/-- Lemma 4.2 (`\label{168}`): under `(c1)`–`(c5)` with `r = 1`, `η ↦ z*(0; (τ, η))` is `C^1` on
`ℝ^d` for every `τ ≥ 0`. -/
theorem contDiff_one_auxZ_zero {d : ℕ}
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
    ContDiff ℝ 1 (fun ζ ↦ auxZ A P Q f τ ζ 0) := by
  have hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b) := fun _ hb ↦
    integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hs ↦ hf.nonneg_u hs) hc2 hb
  have hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b) := fun _ hb ↦
    integrableOn_Icc_of_hasBoundedGreenIntegral hA hc1.projectors
      (fun _ hs ↦ hf.nonneg_v hs) hc3.hasBoundedGreenIntegral hb
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun η ↦ (hasFDerivAt_auxZ_zero hA hf hc1 hc2 hc3 hc4 hc5 hτ η).2.differentiableAt, ?_⟩
  let F' : EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun η s ↦ (greenOp A P Q 0 s).comp
      ((fderiv ℝ (f s) (quasilinearSol A f τ η s)).comp
        (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η))
  let B : ℝ → ℝ := fun s ↦
    ‖greenOp A P Q 0 s‖ * v s * Real.exp (∫ r in min s τ..max s τ, (‖A r‖ + v r))
  have hfd_eq : fderiv ℝ (fun ζ ↦ auxZ A P Q f τ ζ 0) = fun η ↦ -∫ s in Ici 0, F' η s :=
    funext fun η ↦ fderiv_auxZ_zero hA hf hc1 hc2 hc3 hc4 hc5 hτ η
  rw [hfd_eq]
  refine Continuous.neg (MeasureTheory.continuous_of_dominated
    (fun η ↦ aestronglyMeasurable_auxZ_zero_fderiv_integrand hA.continuousOn hc1.projectors
      hf hc4 hu_loc hv_loc hτ η)
    (fun η ↦ ?_)
    (integrableOn_auxZ_zero_dominator hA hf hc1 hc3 hc5 hτ)
    ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hs0 : 0 ≤ s := hs
    calc ‖F' η s‖
        ≤ ‖greenOp A P Q 0 s‖ *
            ‖(fderiv ℝ (f s) (quasilinearSol A f τ η s)).comp
              (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖greenOp A P Q 0 s‖ *
            (‖fderiv ℝ (f s) (quasilinearSol A f τ η s)‖ *
              ‖fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖greenOp A P Q 0 s‖ *
            (v s * Real.exp (∫ r in min s τ..max s τ, (‖A r‖ + v r))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hf.norm_fderiv_le hs0 _)
              (norm_fderiv_quasilinearSol_le hA.continuousOn hf hc4 hu_loc hv_loc hτ hs0 η)
              (norm_nonneg _) (hf.nonneg_v hs0))
            (norm_nonneg _)
      _ = B s := by dsimp only [B]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hs0 : 0 ≤ s := hs
    have hcd_sol : ContDiff ℝ 1 (fun ζ ↦ quasilinearSol A f τ ζ s) :=
      contDiff_quasilinearSol_state hA.continuousOn hf hc4 hu_loc hv_loc hs0 hτ
    have hcd_f : ContDiff ℝ 1 (f s) := hc4.contDiff hs0
    have hc_df : Continuous (fun η ↦ fderiv ℝ (f s) (quasilinearSol A f τ η s)) :=
      (hcd_f.continuous_fderiv one_ne_zero).comp hcd_sol.continuous
    have hc_dy : Continuous (fun η ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η) :=
      hcd_sol.continuous_fderiv one_ne_zero
    exact continuous_const.clm_comp (hc_df.clm_comp hc_dy)

end AuxZZeroRegularity

/-! ### 3. Variational Uniqueness Helpers for `(∂G/∂η)(τ, η)` Invertibility -/

section VariationalUniquenessHelpers

private lemma exists_setIntegral_Ioi_le {φ : ℝ → ℝ}
    (hφ_nn : ∀ s ≥ 0, 0 ≤ φ s)
    (hφ_int : IntegrableOn φ (Ici 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T ≥ 0, ∫ s in Ioi T, φ s ≤ ε := by
  let fn : ℕ → ℝ → ℝ := fun n ↦ (Ioi (n : ℝ)).indicator φ
  have hlim : Tendsto (fun n : ℕ ↦ ∫ s in Ici 0, fn n s) atTop
      (𝓝 (∫ _ in Ici (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence φ
      (fun n ↦ hφ_int.aestronglyMeasurable.indicator measurableSet_Ioi) hφ_int
      (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      exact (norm_indicator_le_norm_self φ s).trans_eq (Real.norm_of_nonneg (hφ_nn s hs))
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with s _
      obtain ⟨N, hN⟩ := exists_nat_gt s
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hnot : ¬ ((n : ℝ) < s) := not_lt.mpr (hN.le.trans (Nat.cast_le.mpr hn))
      simp [fn, hnot]
  rw [integral_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
  have heq : ∫ s in Ici 0, fn n s = ∫ s in Ioi (n : ℝ), φ s := by
    dsimp only [fn]
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ici (Nat.cast_nonneg n))]
  exact ⟨(n : ℝ), Nat.cast_nonneg n, (heq ▸ hn).le⟩

/-- Duhamel equation along `[0, ∞)` for the directional spatial variation
`z(t) = ∂_η y(t, τ, η) u₀`. -/
theorem fderiv_quasilinearSol_eq_duhamel_zero {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {u v : ℝ → ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u v)
    (hc4 : HasSpatialSmoothness f 1)
    (hu_loc : ∀ b ≥ 0, IntegrableOn u (Icc 0 b))
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    {τ : ℝ} (hτ : 0 ≤ τ) (η u₀ : EuclideanSpace ℝ (Fin d)) :
    (∀ b ≥ 0, IntegrableOn
      (fun s ↦ transitionOp A 0 s
        (fderiv ℝ (f s) (quasilinearSol A f τ η s)
          (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η u₀))) (Icc 0 b)) ∧
    (∀ t ≥ 0,
      fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η u₀ =
        transitionOp A t 0
          (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ 0) η u₀ +
            ∫ s in (0 : ℝ)..t, transitionOp A 0 s
              (fderiv ℝ (f s) (quasilinearSol A f τ η s)
                (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η u₀)))) ∧
    ContinuousOn (fun t ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η u₀) (Ici 0) := by
  let z : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ t) η u₀
  let B_op : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun s ↦ fderiv ℝ (f s) (quasilinearSol A f τ η s)
  have hstep : ∀ t ≥ 0,
      IntegrableOn (fun s ↦ transitionOp A 0 s (B_op s (z s))) (Icc 0 t) ∧
      z t = transitionOp A t 0 (z 0 + ∫ s in (0 : ℝ)..t, transitionOp A 0 s (B_op s (z s))) := by
    intro t ht
    let G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) :=
      fun ζ s ↦ transitionOp A 0 s (f s (quasilinearSol A f τ ζ s))
    let G' : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun s ↦ (transitionOp A 0 s).comp
        ((B_op s).comp (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η))
    have hduh_all : ∀ ζ, quasilinearSol A f τ ζ t =
        transitionOp A t 0 (quasilinearSol A f τ ζ 0 + ∫ s in Ioc 0 t, G ζ s) := fun ζ ↦ by
      have hc0 := quasilinearSol_comp_of_integrable hA.continuousOn hf hv_loc ht le_rfl hτ ζ
      have hd0 := quasilinearSol_eq_duhamel hA.continuousOn hf hv_loc ht le_rfl
        (quasilinearSol A f τ ζ 0)
      have hy_c : ContinuousOn (quasilinearSol A f τ ζ) (Icc 0 t) := fun s hs ↦
        ((hasDerivWithinAt_quasilinearSol hA.continuousOn hf hc4 hu_loc hv_loc hτ hs.1
          ζ).continuousWithinAt).mono Icc_subset_Ici_self
      have hf_c : ContinuousOn (fun s ↦ f s (quasilinearSol A f τ ζ s)) (Icc 0 t) :=
        hf.continuousOn.comp (continuousOn_id.prodMk hy_c) fun s hs ↦ ⟨hs.1, mem_univ _⟩
      have hG_int_Icc : IntegrableOn (G ζ) (Icc 0 t) :=
        (((continuous_transitionOp_snd hA.continuousOn 0).continuousOn.mono
          Icc_subset_Ici_self).clm_apply hf_c).integrableOn_Icc
      have hG_ii : IntervalIntegrable (G ζ) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hG_int_Icc
      have hcongr : ∫ s in (0 : ℝ)..t,
          transitionOp A t s (f s (quasilinearSol A f 0 (quasilinearSol A f τ ζ 0) s)) =
          transitionOp A t 0 (∫ s in Ioc 0 t, G ζ s) := by
        rw [← intervalIntegral.integral_of_le ht,
          ← ContinuousLinearMap.intervalIntegral_comp_comm _ hG_ii]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs0 : 0 ≤ s := (uIcc_of_le ht ▸ hs).1
        dsimp only [G]
        rw [quasilinearSol_comp_of_integrable hA.continuousOn hf hv_loc hs0 le_rfl hτ ζ,
          transitionOp_comp_apply hA.continuousOn t 0 s]
      rw [← hc0, hd0, hcongr, map_add]
    have hG_int_all : ∀ ζ, IntegrableOn (G ζ) (Ioc 0 t) := fun ζ ↦ by
      have hy_c : ContinuousOn (quasilinearSol A f τ ζ) (Icc 0 t) := fun s hs ↦
        ((hasDerivWithinAt_quasilinearSol hA.continuousOn hf hc4 hu_loc hv_loc hτ hs.1
          ζ).continuousWithinAt).mono Icc_subset_Ici_self
      have hf_c : ContinuousOn (fun s ↦ f s (quasilinearSol A f τ ζ s)) (Icc 0 t) :=
        hf.continuousOn.comp (continuousOn_id.prodMk hy_c) fun s hs ↦ ⟨hs.1, mem_univ _⟩
      exact ((((continuous_transitionOp_snd hA.continuousOn 0).continuousOn.mono
        Icc_subset_Ici_self).clm_apply hf_c).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hG'_meas : AEStronglyMeasurable G' (volume.restrict (Ioc 0 t)) := by
      have hy_c : ContinuousOn (quasilinearSol A f τ η) (Ioi 0) := fun s hs ↦
        (hasDerivAt_quasilinearSol hA.continuousOn hf hc4 hu_loc hv_loc hτ hs
          η).continuousAt.continuousWithinAt
      have hB_c : ContinuousOn B_op (Ioi 0) :=
        hc4.continuousOn_fderiv.comp (continuousOn_id.prodMk hy_c)
          fun s (hs : 0 < s) ↦ ⟨hs.le, mem_univ _⟩
      have hdy_c : ContinuousOn
          (fun s ↦ fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η) (Ioi 0) := fun s hs ↦
        (hasDerivAt_fderiv_quasilinearSol hA.continuousOn hf hc4 hu_loc hv_loc hτ hs
          η).continuousAt.continuousWithinAt
      have hG'_c : ContinuousOn G' (Ioc 0 t) :=
        (((continuous_transitionOp_snd hA.continuousOn 0).continuousOn.mono
          Ioi_subset_Ici_self).clm_comp (hB_c.clm_comp hdy_c)).mono Ioc_subset_Ioi_self
      exact hG'_c.aestronglyMeasurable measurableSet_Ioc
    set b := max t τ
    have hb0 : 0 ≤ b := ht.trans (le_max_left t τ)
    let w : ℝ → ℝ := fun r ↦ ‖A r‖ + v r
    have hw_int : IntegrableOn w (Icc 0 b) :=
      (hA.continuousOn.mono Icc_subset_Ici_self).norm.integrableOn_Icc.add (hv_loc b hb0)
    set C₀ := Real.exp (M * t) * Real.exp (∫ r in Icc 0 b, w r)
    have hbound_int : Integrable (fun s ↦ C₀ * v s) (volume.restrict (Ioc 0 t)) :=
      ((hv_loc t ht).mono_set Ioc_subset_Icc_self).const_mul C₀
    obtain ⟨hG'_int, hG_fd⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
      (μ := volume.restrict (Ioc 0 t)) (F := G) (F' := G') (bound := fun s ↦ C₀ * v s)
      (s := univ) univ_mem
      (fun ζ _ ↦ (hG_int_all ζ).aestronglyMeasurable)
      (hG_int_all η) hG'_meas
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs ζ _
        have hs0 : 0 ≤ s := hs.1.le
        have hX_le : ‖transitionOp A 0 s‖ ≤ Real.exp (M * t) := by
          refine (norm_transitionOp_le_exp_mul hA.continuousOn
            (fun r hr ↦ hA.norm_le hr) 0 s).trans ?_
          rw [zero_sub, abs_neg, abs_of_nonneg hs0]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hA.pos.le)
        have hexp_le : Real.exp (∫ r in min s τ..max s τ, w r) ≤
            Real.exp (∫ r in Icc 0 b, w r) := by
          refine Real.exp_le_exp.mpr ?_
          rw [intervalIntegral.integral_of_le (min_le_max (a := s) (b := τ))]
          refine setIntegral_mono_set hw_int
            (ae_restrict_of_forall_mem measurableSet_Icc
              fun r hr ↦ add_nonneg (norm_nonneg _) (hf.nonneg_v hr.1)) ?_
          exact Eventually.of_forall fun _ hr ↦ Icc_subset_Icc (le_min hs0 hτ)
            (max_le (hs.2.trans (le_max_left t τ)) (le_max_right t τ)) (Ioc_subset_Icc_self hr)
        calc ‖G ζ s - G η s‖
            = ‖transitionOp A 0 s
                (f s (quasilinearSol A f τ ζ s) - f s (quasilinearSol A f τ η s))‖ := by
                dsimp only [G]; rw [← map_sub]
          _ ≤ ‖transitionOp A 0 s‖ *
                (v s * ‖quasilinearSol A f τ ζ s - quasilinearSol A f τ η s‖) :=
                ((transitionOp A 0 s).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_left (hf.norm_sub_le hs0 _ _) (norm_nonneg _))
          _ ≤ Real.exp (M * t) *
                (v s * (‖ζ - η‖ * Real.exp (∫ r in min s τ..max s τ, w r))) :=
                mul_le_mul hX_le
                  (mul_le_mul_of_nonneg_left
                    (norm_quasilinearSol_sub_le hA.continuousOn hf hc4 hu_loc hv_loc hτ hs0 ζ η)
                    (hf.nonneg_v hs0))
                  (mul_nonneg (hf.nonneg_v hs0) (norm_nonneg _)) (Real.exp_nonneg _)
          _ ≤ Real.exp (M * t) * (v s * (‖ζ - η‖ * Real.exp (∫ r in Icc 0 b, w r))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)) (hf.nonneg_v hs0))
                  (Real.exp_nonneg _)
          _ = (C₀ * v s) * ‖ζ - η‖ := by dsimp only [C₀]; ring)
      hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs0 : 0 ≤ s := hs.1.le
        have hsol_d : DifferentiableAt ℝ (fun ζ ↦ quasilinearSol A f τ ζ s) η :=
          (contDiff_quasilinearSol_state hA.continuousOn hf hc4 hu_loc hv_loc hs0
            hτ).differentiable one_ne_zero η
        have hf_d : DifferentiableAt ℝ (f s) (quasilinearSol A f τ η s) :=
          (hc4.contDiff hs0).differentiable one_ne_zero _
        exact (transitionOp A 0 s).hasFDerivAt.comp η (hf_d.hasFDerivAt.comp η hsol_d.hasFDerivAt))
    have hGu_Ioc : IntegrableOn (fun s ↦ transitionOp A 0 s (B_op s (z s))) (Ioc 0 t) :=
      hG'_int.apply_continuousLinearMap u₀
    have hGu_Icc : IntegrableOn (fun s ↦ transitionOp A 0 s (B_op s (z s))) (Icc 0 t) :=
      hGu_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm
    have hsol0_d : DifferentiableAt ℝ (fun ζ ↦ quasilinearSol A f τ ζ 0) η :=
      (contDiff_quasilinearSol_state hA.continuousOn hf hc4 hu_loc hv_loc le_rfl hτ).differentiable
        one_ne_zero η
    have htot_fd : HasFDerivAt (fun ζ ↦ quasilinearSol A f τ ζ t)
        ((transitionOp A t 0).comp
          (fderiv ℝ (fun ζ ↦ quasilinearSol A f τ ζ 0) η + ∫ s in Ioc 0 t, G' s)) η := by
      have heq := funext hduh_all
      rw [heq]
      exact (transitionOp A t 0).hasFDerivAt.comp η (hsol0_d.hasFDerivAt.add hG_fd)
    refine ⟨hGu_Icc, ?_⟩
    dsimp only [z]
    rw [htot_fd.fderiv, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.integral_apply hG'_int u₀, intervalIntegral.integral_of_le ht]
    rfl
  refine ⟨fun b hb ↦ (hstep b hb).1, fun t ht ↦ (hstep t ht).2, ?_⟩
  have hprim_cont : ContinuousOn
      (fun t ↦ ∫ s in (0 : ℝ)..t, transitionOp A 0 s (B_op s (z s))) (Ici 0) :=
    continuousOn_primitive_Ici fun b hb ↦ (hstep b hb).1
  have hrhs_cont : ContinuousOn
      (fun t ↦ transitionOp A t 0 (z 0 + ∫ s in (0 : ℝ)..t, transitionOp A 0 s (B_op s (z s))))
      (Ici 0) :=
    (continuous_transitionOp_fst hA.continuousOn 0).continuousOn.clm_apply
      (continuousOn_const.add hprim_cont)
  exact hrhs_cont.congr fun t ht ↦ (hstep t ht).2

/-- Green-kernel splitting for a solution `z` of the homogeneous variational equation on `[0, ∞)`
satisfying `z(0) = ∫₀^∞ G(0, s) B(s) z(s) ds`. -/
theorem variational_green_split {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hv_nn : ∀ s ≥ 0, 0 ≤ v s)
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc5 : HasIntegrableGrowthBound A K h v)
    {B_op : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hB_cont : ContinuousOn B_op (Ici 0))
    (hz_cont : ContinuousOn z (Ici 0))
    (hB_norm : ∀ s ≥ 0, ‖B_op s‖ ≤ v s)
    (hz_growth : ∀ s ≥ 0, ‖z s‖ ≤ ‖z 0‖ * Real.exp (∫ r in (0 : ℝ)..s, (‖A r‖ + v r)))
    (hz_duh : ∀ t ≥ 0, z t = transitionOp A t 0
      (z 0 + ∫ s in (0 : ℝ)..t, transitionOp A 0 s (B_op s (z s))))
    (hz0_eq : z 0 = ∫ s in Ici 0, greenOp A P Q 0 s (B_op s (z s))) :
    ∀ t ≥ 0,
      IntegrableOn (fun s ↦ (transitionOp A t s).comp (P s) (B_op s (z s))) (Icc 0 t) ∧
      IntegrableOn (fun s ↦ (transitionOp A t s).comp (Q s) (B_op s (z s))) (Ioi t) ∧
      z t = (∫ s in Icc 0 t, (transitionOp A t s).comp (P s) (B_op s (z s))) -
        ∫ s in Ioi t, (transitionOp A t s).comp (Q s) (B_op s (z s)) := by
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ B_op s (z s)
  have hg_cont : ContinuousOn g (Ici 0) := hB_cont.clm_apply hz_cont
  let q0 : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (transitionOp A 0 s).comp (Q s) (g s)
  have hq0_cont : ContinuousOn q0 (Ici 0) :=
    ((continuous_transitionOp_snd hA 0).continuousOn.clm_comp (hc1.projectors.continuousOn_Q hA))
      |>.clm_apply hg_cont
  have hL_int : IntegrableOn
      (fun s ↦ K s * h s * v s * Real.exp (∫ r in (0 : ℝ)..s, (‖A r‖ + v r))) (Ici 0) :=
    (hasIntegrableGrowthBound_iff.mp hc5) 0 le_rfl
  have hq0_int : IntegrableOn q0 (Ici 0) := by
    refine (hL_int.const_mul ‖z 0‖).mono' (hq0_cont.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hs0 : 0 ≤ s := hs
    have hQ_le : ‖(transitionOp A 0 s).comp (Q s)‖ ≤ K s * h s := by
      simpa [hc1.h_zero] using hc1.norm_comp_Q_le le_rfl hs0
    calc ‖q0 s‖
        ≤ ‖(transitionOp A 0 s).comp (Q s)‖ * (‖B_op s‖ * ‖z s‖) :=
          (((transitionOp A 0 s).comp (Q s)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((B_op s).le_opNorm _) (norm_nonneg _))
      _ ≤ (K s * h s) * (v s * (‖z 0‖ * Real.exp (∫ r in (0 : ℝ)..s, (‖A r‖ + v r)))) :=
          mul_le_mul hQ_le
            (mul_le_mul (hB_norm s hs0) (hz_growth s hs0) (norm_nonneg _) (hv_nn s hs0))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (hc1.nonneg_K hs0) (hc1.pos_h hs0).le)
      _ = ‖z 0‖ * (K s * h s * v s * Real.exp (∫ r in (0 : ℝ)..s, (‖A r‖ + v r))) := by ring
  have hz0_q0 : z 0 = -∫ s in Ici 0, q0 s := by
    have heq_Ioi : ∫ s in Ioi 0, greenOp A P Q 0 s (g s) = -∫ s in Ioi 0, q0 s := by
      rw [← MeasureTheory.integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      dsimp only [q0]
      rw [greenOp_of_lt A P Q hs, neg_apply]
    rw [hz0_eq, setIntegral_congr_set Ioi_ae_eq_Ici.symm, heq_Ioi,
      setIntegral_congr_set Ioi_ae_eq_Ici]
  intro t ht
  have hunion : Icc 0 t ∪ Ioi t = Ici 0 := Icc_union_Ioi_eq_Ici ht
  have hdisj : Disjoint (Icc 0 t) (Ioi t) :=
    disjoint_left.mpr fun s hs1 hs2 ↦ not_lt_of_ge hs1.2 hs2
  have hq0_left : IntegrableOn q0 (Icc 0 t) := hq0_int.mono_set Icc_subset_Ici_self
  have hq0_right : IntegrableOn q0 (Ioi t) := hq0_int.mono_set fun s hs ↦ ht.trans hs.le
  have hx0_left : IntegrableOn (fun s ↦ transitionOp A 0 s (g s)) (Icc 0 t) :=
    (((continuous_transitionOp_snd hA 0).continuousOn.clm_apply hg_cont).mono
      Icc_subset_Ici_self).integrableOn_Icc
  have hP_eq : EqOn (fun s ↦ (transitionOp A t s).comp (P s) (g s))
      (fun s ↦ transitionOp A t 0 (transitionOp A 0 s (g s) - q0 s)) (Icc 0 t) := by
    intro s hs
    have hPs : P s = ContinuousLinearMap.id ℝ _ - Q s :=
      eq_sub_of_add_eq (hc1.projectors.add_eq_id hs.1)
    dsimp only [q0]
    rw [ContinuousLinearMap.comp_apply, hPs, sub_apply, ContinuousLinearMap.id_apply,
      map_sub, map_sub, transitionOp_comp_apply hA t 0 s (g s),
      ContinuousLinearMap.comp_apply, transitionOp_comp_apply hA t 0 s (Q s (g s))]
  have hQ_eq : EqOn (fun s ↦ (transitionOp A t s).comp (Q s) (g s))
      (fun s ↦ transitionOp A t 0 (q0 s)) (Ioi t) := fun s _ ↦ by
    dsimp only [q0]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      transitionOp_comp_apply hA t 0 s (Q s (g s))]
  have hint_P : IntegrableOn (fun s ↦ (transitionOp A t s).comp (P s) (g s)) (Icc 0 t) :=
    IntegrableOn.congr_fun ((transitionOp A t 0).integrable_comp (hx0_left.sub hq0_left))
      hP_eq.symm measurableSet_Icc
  have hint_Q : IntegrableOn (fun s ↦ (transitionOp A t s).comp (Q s) (g s)) (Ioi t) :=
    IntegrableOn.congr_fun ((transitionOp A t 0).integrable_comp hq0_right)
      hQ_eq.symm measurableSet_Ioi
  refine ⟨hint_P, hint_Q, ?_⟩
  have hsplit_q0 : ∫ s in Ici 0, q0 s = (∫ s in Icc 0 t, q0 s) + (∫ s in Ioi t, q0 s) := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hq0_left hq0_right]
  have hx0_ii : ∫ s in (0 : ℝ)..t, transitionOp A 0 s (g s) =
      ∫ s in Icc 0 t, transitionOp A 0 s (g s) := by
    rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
      integral_Icc_eq_integral_Ioo]
  have hP_int : ∫ s in Icc 0 t, (transitionOp A t s).comp (P s) (g s) =
      transitionOp A t 0
        ((∫ s in Icc 0 t, transitionOp A 0 s (g s)) - ∫ s in Icc 0 t, q0 s) := by
    have hcomm :=
      ContinuousLinearMap.integral_comp_comm (transitionOp A t 0) (hx0_left.sub hq0_left)
    have hsub : (∫ s in Icc 0 t, (fun x ↦ transitionOp A 0 x (g x) - q0 x) s) =
        (∫ s in Icc 0 t, transitionOp A 0 s (g s)) - ∫ s in Icc 0 t, q0 s :=
      integral_sub hx0_left hq0_left
    rw [setIntegral_congr_fun measurableSet_Icc hP_eq, ← hsub]
    exact hcomm
  have hQ_int : ∫ s in Ioi t, (transitionOp A t s).comp (Q s) (g s) =
      transitionOp A t 0 (∫ s in Ioi t, q0 s) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hQ_eq,
      ContinuousLinearMap.integral_comp_comm (transitionOp A t 0) hq0_right]
  rw [hz_duh t ht, hz0_q0, hsplit_q0, hx0_ii, hP_int, hQ_int, ← map_sub]
  congr 1
  abel

/-- Vanishing at `t = 0` for a homogeneous variational Green solution when `P 0 = 0`. -/
theorem variational_zero_of_P_zero {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hv_nn : ∀ s ≥ 0, 0 ≤ v s)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc5 : HasIntegrableGrowthBound A K h v)
    {B_op : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hB_cont : ContinuousOn B_op (Ici 0))
    (hz_cont : ContinuousOn z (Ici 0))
    (hB_norm : ∀ s ≥ 0, ‖B_op s‖ ≤ v s)
    (hz_growth : ∀ s ≥ 0, ‖z s‖ ≤ ‖z 0‖ * Real.exp (∫ r in (0 : ℝ)..s, (‖A r‖ + v r)))
    (hz_duh : ∀ t ≥ 0, z t = transitionOp A t 0
      (z 0 + ∫ s in (0 : ℝ)..t, transitionOp A 0 s (B_op s (z s))))
    (hgreen : ∀ t ≥ 0,
      IntegrableOn (fun s ↦ (transitionOp A t s).comp (P s) (B_op s (z s))) (Icc 0 t) ∧
      IntegrableOn (fun s ↦ (transitionOp A t s).comp (Q s) (B_op s (z s))) (Ioi t) ∧
      z t = (∫ s in Icc 0 t, (transitionOp A t s).comp (P s) (B_op s (z s))) -
        ∫ s in Ioi t, (transitionOp A t s).comp (Q s) (B_op s (z s)))
    (hP0 : P 0 = 0) :
    z 0 = 0 := by
  have hPs : ∀ s ≥ 0, P s = 0 := fun s hs ↦ by
    rw [hc1.projectors.eq_conj_zero_P hA hs, hP0, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero]
  have hQs : ∀ s ≥ 0, Q s = ContinuousLinearMap.id ℝ _ := fun s hs ↦ by
    have hadd := hc1.projectors.add_eq_id hs
    rwa [hPs s hs, zero_add] at hadd
  let Ψ₀ : ℝ → ℝ := fun s ↦ Real.exp (∫ r in (0 : ℝ)..s, (‖A r‖ + v r))
  let L_int : ℝ → ℝ := fun s ↦ K s * h s * v s * Ψ₀ s
  have hL_nn : ∀ s ≥ 0, 0 ≤ L_int s := fun s hs ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hc1.nonneg_K hs) (hc1.pos_h hs).le) (hv_nn s hs))
      (Real.exp_nonneg _)
  have hL_int : IntegrableOn L_int (Ici 0) := (hasIntegrableGrowthBound_iff.mp hc5) 0 le_rfl
  let w : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ transitionOp A 0 t (z t)
  have hw_cont : ContinuousOn w (Ici 0) :=
    (continuous_transitionOp_snd hA 0).continuousOn.clm_apply hz_cont
  have hz_eq_w : ∀ s, z s = transitionOp A s 0 (w s) := fun s ↦
    (transitionOp_comp_symm_apply hA s 0 (z s)).symm
  have hX0s_le : ∀ s ≥ 0, ‖transitionOp A 0 s‖ ≤ K s * h s := fun s hs ↦ by
    have h1 := hc1.norm_comp_Q_le le_rfl hs
    rwa [hQs s hs, ContinuousLinearMap.comp_id, hc1.h_zero, div_one] at h1
  have hXs0_le : ∀ s ≥ 0, ‖transitionOp A s 0‖ ≤ Ψ₀ s := fun s hs ↦ by
    refine (norm_transitionOp_le_exp_integral_of_le hA le_rfl hs).trans (Real.exp_le_exp.mpr ?_)
    have hA_int : IntervalIntegrable (fun r ↦ ‖A r‖) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr
        (hA.mono Icc_subset_Ici_self).norm.integrableOn_Icc
    have hv_ii : IntervalIntegrable v volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr (hv_loc s hs)
    exact intervalIntegral.integral_mono_on hs hA_int (hA_int.add hv_ii)
      fun r hr ↦ le_add_of_nonneg_right (hv_nn r hr.1)
  have hterm_le_w : ∀ s ≥ 0, ‖transitionOp A 0 s (B_op s (z s))‖ ≤ L_int s * ‖w s‖ := fun s hs ↦ by
    rw [hz_eq_w s]
    calc ‖transitionOp A 0 s (B_op s (transitionOp A s 0 (w s)))‖
        ≤ ‖transitionOp A 0 s‖ * (‖B_op s‖ * (‖transitionOp A s 0‖ * ‖w s‖)) :=
          ((transitionOp A 0 s).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left
              (((B_op s).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left ((transitionOp A s 0).le_opNorm _) (norm_nonneg _)))
              (norm_nonneg _))
      _ ≤ (K s * h s) * (v s * (Ψ₀ s * ‖w s‖)) :=
          mul_le_mul (hX0s_le s hs)
            (mul_le_mul (hB_norm s hs)
              (mul_le_mul_of_nonneg_right (hXs0_le s hs) (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hv_nn s hs))
            (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
            (mul_nonneg (hc1.nonneg_K hs) (hc1.pos_h hs).le)
      _ = L_int s * ‖w s‖ := by dsimp only [L_int]; ring
  have hterm_le_0 : ∀ s ≥ 0, ‖transitionOp A 0 s (B_op s (z s))‖ ≤ ‖z 0‖ * L_int s := fun s hs ↦ by
    calc ‖transitionOp A 0 s (B_op s (z s))‖
        ≤ ‖transitionOp A 0 s‖ * (‖B_op s‖ * ‖z s‖) :=
          ((transitionOp A 0 s).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((B_op s).le_opNorm _) (norm_nonneg _))
      _ ≤ (K s * h s) * (v s * (‖z 0‖ * Ψ₀ s)) :=
          mul_le_mul (hX0s_le s hs)
            (mul_le_mul (hB_norm s hs) (hz_growth s hs) (norm_nonneg _) (hv_nn s hs))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (hc1.nonneg_K hs) (hc1.pos_h hs).le)
      _ = ‖z 0‖ * L_int s := by dsimp only [L_int]; ring
  have hw_tail : ∀ t ≥ 0,
      IntegrableOn (fun s ↦ transitionOp A 0 s (B_op s (z s))) (Ioi t) ∧
      w t = -∫ s in Ioi t, transitionOp A 0 s (B_op s (z s)) := fun t ht ↦ by
    obtain ⟨_, hQ_int, hzt⟩ := hgreen t ht
    have hP_zero : ∫ s in Icc 0 t, (transitionOp A t s).comp (P s) (B_op s (z s)) = 0 := by
      have heq0 : EqOn (fun s ↦ (transitionOp A t s).comp (P s) (B_op s (z s)))
          (fun _ ↦ 0) (Icc 0 t) := fun s hs ↦ by simp [hPs s hs.1]
      rw [setIntegral_congr_fun measurableSet_Icc heq0, integral_zero]
    have hcongr_Q : EqOn
        (fun s ↦ transitionOp A 0 t ((transitionOp A t s).comp (Q s) (B_op s (z s))))
        (fun s ↦ transitionOp A 0 s (B_op s (z s))) (Ioi t) := fun s hs ↦ by
      have hs0 : 0 ≤ s := ht.trans hs.le
      dsimp only
      rw [hQs s hs0, ContinuousLinearMap.comp_id, transitionOp_comp_apply hA 0 t s]
    have hint_0s : IntegrableOn (fun s ↦ transitionOp A 0 s (B_op s (z s))) (Ioi t) :=
      IntegrableOn.congr_fun ((transitionOp A 0 t).integrable_comp hQ_int)
        hcongr_Q measurableSet_Ioi
    refine ⟨hint_0s, ?_⟩
    dsimp only [w]
    rw [hzt, hP_zero, zero_sub, map_neg,
      ← ContinuousLinearMap.integral_comp_comm (transitionOp A 0 t) hQ_int,
      setIntegral_congr_fun measurableSet_Ioi hcongr_Q]
  have hw_bdd_val : ∀ t ≥ 0, ‖w t‖ ≤ ∫ s in Ici 0, ‖z 0‖ * L_int s := fun t ht ↦ by
    obtain ⟨hint_t, hwt⟩ := hw_tail t ht
    rw [hwt, norm_neg]
    calc ‖∫ s in Ioi t, transitionOp A 0 s (B_op s (z s))‖
        ≤ ∫ s in Ioi t, ‖transitionOp A 0 s (B_op s (z s))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioi t, ‖z 0‖ * L_int s :=
          setIntegral_mono_on hint_t.norm
            (IntegrableOn.mono_set (hL_int.const_mul ‖z 0‖) fun s hs ↦ ht.trans hs.le)
            measurableSet_Ioi fun s hs ↦ hterm_le_0 s (ht.trans hs.le)
      _ ≤ ∫ s in Ici 0, ‖z 0‖ * L_int s :=
          setIntegral_mono_set (hL_int.const_mul ‖z 0‖)
            (ae_restrict_of_forall_mem measurableSet_Ici
              fun s hs ↦ mul_nonneg (norm_nonneg _) (hL_nn s hs))
            (Eventually.of_forall fun s (hs : t < s) ↦ ht.trans hs.le)
  obtain ⟨T, hT, hT_half⟩ := exists_setIntegral_Ioi_le hL_nn hL_int (ε := 1 / 2) (by norm_num)
  set S := sSup ((fun t ↦ ‖w t‖) '' Ici T)
  have hS_bdd : BddAbove ((fun t ↦ ‖w t‖) '' Ici T) :=
    ⟨∫ s in Ici 0, ‖z 0‖ * L_int s, by rintro _ ⟨t, ht, rfl⟩; exact hw_bdd_val t (hT.trans ht)⟩
  have hS_nn : 0 ≤ S := (norm_nonneg (w T)).trans (le_csSup hS_bdd ⟨T, le_rfl, rfl⟩)
  have hS_le : S ≤ (1 / 2) * S := by
    refine csSup_le ⟨‖w T‖, T, le_rfl, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    have ht0 : 0 ≤ t := hT.trans ht
    obtain ⟨hint_t, hwt⟩ := hw_tail t ht0
    have hL_Ioi : IntegrableOn L_int (Ioi t) := hL_int.mono_set fun s hs ↦ ht0.trans hs.le
    rw [hwt, norm_neg]
    calc ‖∫ s in Ioi t, transitionOp A 0 s (B_op s (z s))‖
        ≤ ∫ s in Ioi t, ‖transitionOp A 0 s (B_op s (z s))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioi t, L_int s * S := by
          refine setIntegral_mono_on hint_t.norm (hL_Ioi.mul_const S) measurableSet_Ioi
            fun s hs ↦ ?_
          have hsT : T ≤ s := ht.trans hs.le
          exact (hterm_le_w s (ht0.trans hs.le)).trans
            (mul_le_mul_of_nonneg_left (le_csSup hS_bdd ⟨s, hsT, rfl⟩)
              (hL_nn s (ht0.trans hs.le)))
      _ = (∫ s in Ioi t, L_int s) * S := MeasureTheory.integral_mul_const S _
      _ ≤ (∫ s in Ioi T, L_int s) * S := by
          refine mul_le_mul_of_nonneg_right ?_ hS_nn
          exact setIntegral_mono_set (hL_int.mono_set fun s hs ↦ hT.trans hs.le)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ hL_nn s (hT.trans hs.le))
            (Eventually.of_forall fun _ hr ↦ Ioi_subset_Ioi ht hr)
      _ ≤ (1 / 2) * S := mul_le_mul_of_nonneg_right hT_half hS_nn
  have hS_zero : S = 0 := by linarith
  have hwT_zero : w T = 0 := norm_le_zero_iff.mp
    ((le_csSup hS_bdd ⟨T, le_rfl, rfl⟩).trans_eq hS_zero)
  have hw_duh : ∀ t ≥ 0, w t = w 0 + ∫ s in (0 : ℝ)..t, transitionOp A 0 s (B_op s (z s)) := by
    intro t ht
    dsimp only [w]
    rw [hz_duh t ht, transitionOp_comp_symm_apply hA 0 t, transitionOp_self,
      ContinuousLinearMap.id_apply]
  have hg_cont : ContinuousOn (fun s ↦ transitionOp A 0 s (B_op s (z s))) (Ici 0) :=
    (continuous_transitionOp_snd hA 0).continuousOn.clm_apply (hB_cont.clm_apply hz_cont)
  have hw0_le := le_mul_exp_of_le_add_integral_Icc_right (y := fun t ↦ ‖w t‖) (w := L_int)
    (a := 0) (b := T) (C := 0) le_rfl (hw_cont.norm.mono Icc_subset_Ici_self)
    (fun _ _ ↦ norm_nonneg _) (fun s hs ↦ hL_nn s hs.1) (hL_int.mono_set Icc_subset_Ici_self)
    (fun t ht ↦ by
      have hi_0t : IntervalIntegrable (fun s ↦ transitionOp A 0 s (B_op s (z s))) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hg_cont.mono Icc_subset_Ici_self).integrableOn_Icc
      have hi_tT : IntervalIntegrable (fun s ↦ transitionOp A 0 s (B_op s (z s))) volume t T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          ((hg_cont.mono Icc_subset_Ici_self).mono (Icc_subset_Icc_left ht.1)).integrableOn_Icc
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi_0t hi_tT
      have hwt_eq : w t = -(∫ s in t..T, transitionOp A 0 s (B_op s (z s))) := by
        have h1 := hw_duh t ht.1
        have h2 := hw_duh T hT
        rw [hwT_zero, ← hadd, ← add_assoc, ← h1] at h2
        exact eq_neg_of_add_eq_zero_left h2.symm
      rw [hwt_eq, norm_neg, zero_add]
      refine intervalIntegral.norm_integral_le_of_norm_le ht.2
        (Eventually.of_forall fun s hs ↦ hterm_le_w s (ht.1.trans hs.1.le)) ?_
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.2]
      exact ((hL_int.mono_set Icc_subset_Ici_self).mono_set
        (Icc_subset_Icc_left ht.1)).mul_continuousOn
        ((hw_cont.norm.mono Icc_subset_Ici_self).mono (Icc_subset_Icc_left ht.1))
        isCompact_Icc)
    ⟨le_rfl, hT⟩
  rw [zero_mul] at hw0_le
  have hw0 : w 0 = 0 := norm_le_zero_iff.mp hw0_le
  simpa [w] using hw0

private lemma integrableOn_K_mul_of_P_ne_zero {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h v : ℝ → ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hv_nn : ∀ s ≥ 0, 0 ≤ v s)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc5 : HasIntegrableGrowthBound A K h v)
    (hP0 : P 0 ≠ 0) :
    IntegrableOn (fun s ↦ K s * v s) (Ici 0) := by
  let Ψ₀ : ℝ → ℝ := fun s ↦ Real.exp (∫ r in (0 : ℝ)..s, (‖A r‖ + v r))
  let L_int : ℝ → ℝ := fun s ↦ K s * h s * v s * Ψ₀ s
  have hL_int : IntegrableOn L_int (Ici 0) := (hasIntegrableGrowthBound_iff.mp hc5) 0 le_rfl
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, P 0 x₁ ≠ 0 := by
    by_contra! hall
    exact hP0 (ContinuousLinearMap.ext hall)
  let v₁ : EuclideanSpace ℝ (Fin d) := ‖P 0 x₁‖⁻¹ • P 0 x₁
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₁)]
  have hP0_v₁ : P 0 v₁ = v₁ := by
    dsimp only [v₁]
    rw [map_smul]
    congr 1
    exact DFunLike.congr_fun (hc1.projectors.idem_P le_rfl) x₁
  have hinv_h_le : ∀ s ≥ 0, (h s)⁻¹ ≤ K 0 * Ψ₀ s := fun s hs ↦ by
    have hX0s : ‖transitionOp A 0 s‖ ≤ Ψ₀ s := by
      refine (norm_transitionOp_ge_le_exp_integral_of_le hA le_rfl hs).trans
        (Real.exp_le_exp.mpr ?_)
      have hA_int : IntervalIntegrable (fun r ↦ ‖A r‖) volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr
          (hA.mono Icc_subset_Ici_self).norm.integrableOn_Icc
      have hv_ii : IntervalIntegrable v volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr (hv_loc s hs)
      exact intervalIntegral.integral_mono_on hs hA_int (hA_int.add hv_ii)
        fun r hr ↦ le_add_of_nonneg_right (hv_nn r hr.1)
    have hXP : ‖(transitionOp A s 0).comp (P 0)‖ ≤ K 0 * h s := by
      simpa [hc1.h_zero] using hc1.norm_comp_P_le le_rfl hs
    have h1 : 1 ≤ (K 0 * Ψ₀ s) * h s := by
      calc (1 : ℝ) = ‖v₁‖ := hv₁_norm.symm
        _ = ‖transitionOp A 0 s (transitionOp A s 0 (P 0 v₁))‖ := by
              rw [hP0_v₁, transitionOp_comp_symm_apply hA 0 s v₁]
        _ ≤ ‖transitionOp A 0 s‖ * (‖(transitionOp A s 0).comp (P 0)‖ * ‖v₁‖) :=
              ((transitionOp A 0 s).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left
                  (((transitionOp A s 0).comp (P 0)).le_opNorm v₁) (norm_nonneg _))
        _ ≤ Ψ₀ s * ((K 0 * h s) * 1) := by
              rw [hv₁_norm]
              exact mul_le_mul hX0s (mul_le_mul_of_nonneg_right hXP zero_le_one)
                (mul_nonneg (norm_nonneg _) zero_le_one) (Real.exp_nonneg _)
        _ = (K 0 * Ψ₀ s) * h s := by ring
    exact (inv_le_iff_one_le_mul₀' (hc1.pos_h hs)).mpr (by linarith [h1])
  have hΨ_cont : ContinuousOn Ψ₀ (Ici 0) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_primitive_Ici fun b hb ↦
        (hA.mono Icc_subset_Ici_self).norm.integrableOn_Icc.add (hv_loc b hb))
  have hinv_cont : ContinuousOn (fun s ↦ (h s * Ψ₀ s)⁻¹) (Ici 0) :=
    (hc1.continuousOn_h.mul hΨ_cont).inv₀ fun s hs ↦
      mul_ne_zero (hc1.pos_h hs).ne' (Real.exp_pos _).ne'
  have hKv_meas : AEStronglyMeasurable (fun s ↦ K s * v s) (volume.restrict (Ici 0)) := by
    refine (hL_int.aestronglyMeasurable.mul
      (hinv_cont.aestronglyMeasurable measurableSet_Ici)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hhs_ne : h s ≠ 0 := (hc1.pos_h hs).ne'
    have hΨs_ne : Ψ₀ s ≠ 0 := (Real.exp_pos _).ne'
    dsimp only [L_int, Pi.mul_apply]
    field_simp
  refine (hL_int.const_mul (K 0)).mono' hKv_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  have hnn : 0 ≤ K s * v s := mul_nonneg (hc1.nonneg_K hs) (hv_nn s hs)
  rw [Real.norm_of_nonneg hnn]
  calc K s * v s
      = (K s * h s * v s) * (h s)⁻¹ := by
          have hhs_ne : h s ≠ 0 := (hc1.pos_h hs).ne'
          field_simp
    _ ≤ (K s * h s * v s) * (K 0 * Ψ₀ s) :=
          mul_le_mul_of_nonneg_left (hinv_h_le s hs)
            (mul_nonneg (mul_nonneg (hc1.nonneg_K hs) (hc1.pos_h hs).le) (hv_nn s hs))
    _ = K 0 * L_int s := by dsimp only [L_int]; ring

/-- Vanishing at `t = 0` for a homogeneous variational Green solution when `P 0 ≠ 0`. -/
theorem variational_zero_of_P_ne_zero {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {K h v : ℝ → ℝ} {q : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hv_nn : ∀ s ≥ 0, 0 ≤ v s)
    (hv_loc : ∀ b ≥ 0, IntegrableOn v (Icc 0 b))
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc3 : HasContractiveGreenIntegral A P Q v q)
    (hc5 : HasIntegrableGrowthBound A K h v)
    {B_op : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz_cont : ContinuousOn z (Ici 0))
    (hB_norm : ∀ s ≥ 0, ‖B_op s‖ ≤ v s)
    (hz_growth : ∀ s ≥ 0, ‖z s‖ ≤ ‖z 0‖ * Real.exp (∫ r in (0 : ℝ)..s, (‖A r‖ + v r)))
    (hgreen : ∀ t ≥ 0,
      IntegrableOn (fun s ↦ (transitionOp A t s).comp (P s) (B_op s (z s))) (Icc 0 t) ∧
      IntegrableOn (fun s ↦ (transitionOp A t s).comp (Q s) (B_op s (z s))) (Ioi t) ∧
      z t = (∫ s in Icc 0 t, (transitionOp A t s).comp (P s) (B_op s (z s))) -
        ∫ s in Ioi t, (transitionOp A t s).comp (Q s) (B_op s (z s)))
    (hP0 : P 0 ≠ 0) :
    z 0 = 0 := by
  let Ψ₀ : ℝ → ℝ := fun s ↦ Real.exp (∫ r in (0 : ℝ)..s, (‖A r‖ + v r))
  let L_int : ℝ → ℝ := fun s ↦ K s * h s * v s * Ψ₀ s
  have hL_nn : ∀ s ≥ 0, 0 ≤ L_int s := fun s hs ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hc1.nonneg_K hs) (hc1.pos_h hs).le) (hv_nn s hs))
      (Real.exp_nonneg _)
  have hL_int : IntegrableOn L_int (Ici 0) := (hasIntegrableGrowthBound_iff.mp hc5) 0 le_rfl
  have hKv_int : IntegrableOn (fun s ↦ K s * v s) (Ici 0) :=
    integrableOn_K_mul_of_P_ne_zero hA hv_nn hv_loc hc1 hc5 hP0
  have hhz_bdd : ∀ t ≥ 0, h t * ‖z t‖ ≤ ∫ s in Ici 0, ‖z 0‖ * L_int s := fun t ht ↦ by
    obtain ⟨hP_int, hQ_int, hzt⟩ := hgreen t ht
    have hht_nn : 0 ≤ h t := (hc1.pos_h ht).le
    have hP_le : ∀ s ∈ Icc 0 t,
        h t * ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖ ≤ ‖z 0‖ * L_int s := by
      intro s hs
      have hht_le_hs : h t ≤ h s := hc1.antitoneOn_h hs.1 ht hs.2
      have hdiv_le : h t / h s ≤ 1 := (div_le_one (hc1.pos_h hs.1)).mpr hht_le_hs
      have hprod_h : h t * (h t / h s) ≤ h s := by
        calc h t * (h t / h s) ≤ h t * 1 := mul_le_mul_of_nonneg_left hdiv_le hht_nn
          _ = h t := mul_one _
          _ ≤ h s := hht_le_hs
      calc h t * ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖
          ≤ h t * ((K s * (h t / h s)) * (v s * (‖z 0‖ * Ψ₀ s))) :=
            mul_le_mul_of_nonneg_left
              ((((transitionOp A t s).comp (P s)).le_opNorm _).trans
                (mul_le_mul (hc1.norm_comp_P_le hs.1 hs.2)
                  (((B_op s).le_opNorm _).trans
                    (mul_le_mul (hB_norm s hs.1) (hz_growth s hs.1) (norm_nonneg _)
                      (hv_nn s hs.1)))
                  (norm_nonneg _)
                  (mul_nonneg (hc1.nonneg_K hs.1)
                    (div_nonneg hht_nn (hc1.pos_h hs.1).le))))
              hht_nn
        _ = (K s * v s * ‖z 0‖ * Ψ₀ s) * (h t * (h t / h s)) := by ring
        _ ≤ (K s * v s * ‖z 0‖ * Ψ₀ s) * h s :=
            mul_le_mul_of_nonneg_left hprod_h
              (mul_nonneg (mul_nonneg (mul_nonneg (hc1.nonneg_K hs.1) (hv_nn s hs.1))
                (norm_nonneg _)) (Real.exp_nonneg _))
        _ = ‖z 0‖ * L_int s := by dsimp only [L_int]; ring
    have hQ_le : ∀ s ∈ Ioi t,
        h t * ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖ ≤ ‖z 0‖ * L_int s := by
      intro s hs
      have hs0 : 0 ≤ s := ht.trans hs.le
      have hht_ne : h t ≠ 0 := (hc1.pos_h ht).ne'
      calc h t * ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖
          ≤ h t * ((K s * (h s / h t)) * (v s * (‖z 0‖ * Ψ₀ s))) :=
            mul_le_mul_of_nonneg_left
              ((((transitionOp A t s).comp (Q s)).le_opNorm _).trans
                (mul_le_mul (hc1.norm_comp_Q_le ht hs.le)
                  (((B_op s).le_opNorm _).trans
                    (mul_le_mul (hB_norm s hs0) (hz_growth s hs0) (norm_nonneg _) (hv_nn s hs0)))
                  (norm_nonneg _)
                  (mul_nonneg (hc1.nonneg_K hs0)
                    (div_nonneg (hc1.pos_h hs0).le hht_nn))))
              hht_nn
        _ = ‖z 0‖ * L_int s := by
            dsimp only [L_int]
            field_simp
    have hL0_int : IntegrableOn (fun s ↦ ‖z 0‖ * L_int s) (Ici 0) := hL_int.const_mul ‖z 0‖
    have hdisj : Disjoint (Icc 0 t) (Ioi t) :=
      disjoint_left.mpr fun s hs1 hs2 ↦ not_lt_of_ge hs1.2 hs2
    rw [hzt]
    calc h t * ‖(∫ s in Icc 0 t, (transitionOp A t s).comp (P s) (B_op s (z s))) -
            ∫ s in Ioi t, (transitionOp A t s).comp (Q s) (B_op s (z s))‖
        ≤ h t * ((∫ s in Icc 0 t, ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖) +
            ∫ s in Ioi t, ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖) :=
          mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans
              (add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)))
            hht_nn
      _ = (∫ s in Icc 0 t, h t * ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖) +
            (∫ s in Ioi t, h t * ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖) := by
          rw [mul_add, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      _ ≤ (∫ s in Icc 0 t, ‖z 0‖ * L_int s) + (∫ s in Ioi t, ‖z 0‖ * L_int s) :=
          add_le_add
            (setIntegral_mono_on (hP_int.norm.const_mul _)
              (hL0_int.mono_set Icc_subset_Ici_self) measurableSet_Icc hP_le)
            (setIntegral_mono_on (hQ_int.norm.const_mul _)
              (hL0_int.mono_set fun s hs ↦ ht.trans hs.le) measurableSet_Ioi hQ_le)
      _ = ∫ s in Ici 0, ‖z 0‖ * L_int s := by
          rw [← setIntegral_union hdisj measurableSet_Ioi
            (hL0_int.mono_set Icc_subset_Ici_self)
            (hL0_int.mono_set fun s hs ↦ ht.trans hs.le),
            Icc_union_Ioi_eq_Ici ht]
  set q' := max q 0
  have hq'_nn : 0 ≤ q' := le_max_right q 0
  have hq'_lt : q' < 1 := max_lt hc3.lt_one zero_lt_one
  obtain ⟨T, hT, hδ_le⟩ := exists_setIntegral_Ioi_le
    (fun s hs ↦ mul_nonneg (hc1.nonneg_K hs) (hv_nn s hs)) hKv_int
    (ε := (1 - q') / 2) (by linarith)
  set δT := ∫ s in Ioi T, K s * v s
  have hδT_nn : 0 ≤ δT := setIntegral_nonneg measurableSet_Ioi
    fun s hs ↦ mul_nonneg (hc1.nonneg_K (hT.trans hs.le)) (hv_nn s (hT.trans hs.le))
  set Z₁ := sSup ((fun t ↦ ‖z t‖) '' Icc 0 T)
  set M₂ := sSup ((fun t ↦ (h t / h T) * ‖z t‖) '' Ici T)
  have hZ₁_bdd : BddAbove ((fun t ↦ ‖z t‖) '' Icc 0 T) :=
    isCompact_Icc.bddAbove_image (hz_cont.norm.mono Icc_subset_Ici_self)
  have hZ₁_nn : 0 ≤ Z₁ := (norm_nonneg (z 0)).trans (le_csSup hZ₁_bdd ⟨0, ⟨le_rfl, hT⟩, rfl⟩)
  have hM₂_bdd : BddAbove ((fun t ↦ (h t / h T) * ‖z t‖) '' Ici T) := by
    refine ⟨(h T)⁻¹ * ∫ s in Ici 0, ‖z 0‖ * L_int s, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    calc (h t / h T) * ‖z t‖
        = (h T)⁻¹ * (h t * ‖z t‖) := by ring
      _ ≤ (h T)⁻¹ * ∫ s in Ici 0, ‖z 0‖ * L_int s :=
          mul_le_mul_of_nonneg_left (hhz_bdd t (hT.trans ht)) (inv_nonneg.mpr (hc1.pos_h hT).le)
  have hM₂_nn : 0 ≤ M₂ :=
    (mul_nonneg (div_nonneg (hc1.pos_h hT).le (hc1.pos_h hT).le) (norm_nonneg _)).trans
      (le_csSup hM₂_bdd ⟨T, le_rfl, rfl⟩)
  have hP_norm_bound : ∀ {t s : ℝ}, 0 ≤ s → s ≤ t →
      ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖ ≤
        (‖(transitionOp A t s).comp (P s)‖ * v s) * ‖z s‖ := by
    intro t s hs _
    calc ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖
        ≤ ‖(transitionOp A t s).comp (P s)‖ * (v s * ‖z s‖) :=
          (((transitionOp A t s).comp (P s)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left
              (((B_op s).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (hB_norm s hs) (norm_nonneg _)))
              (norm_nonneg _))
      _ = (‖(transitionOp A t s).comp (P s)‖ * v s) * ‖z s‖ := (mul_assoc _ _ _).symm
  have hQ_norm_bound : ∀ {t s : ℝ}, 0 ≤ t → t ≤ s →
      ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖ ≤
        (‖(transitionOp A t s).comp (Q s)‖ * v s) * ‖z s‖ := by
    intro t s ht hts
    have hs0 : 0 ≤ s := ht.trans hts
    calc ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖
        ≤ ‖(transitionOp A t s).comp (Q s)‖ * (v s * ‖z s‖) :=
          (((transitionOp A t s).comp (Q s)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left
              (((B_op s).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (hB_norm s hs0) (norm_nonneg _)))
              (norm_nonneg _))
      _ = (‖(transitionOp A t s).comp (Q s)‖ * v s) * ‖z s‖ := (mul_assoc _ _ _).symm
  have hZ₁_ineq : Z₁ ≤ q' * Z₁ + δT * M₂ := by
    refine csSup_le ⟨‖z 0‖, 0, ⟨le_rfl, hT⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hP_int, hQ_int, hzt⟩ := hgreen t ht.1
    obtain ⟨hGv_P, hGv_Q, hGv_sum⟩ := hc3.hasBoundedGreenIntegral t ht.1
    have hdisj_Q : Disjoint (Ioc t T) (Ioi T) :=
      disjoint_left.mpr fun s hs1 hs2 ↦ not_lt_of_ge hs1.2 hs2
    have hQ_int1 : IntegrableOn
        (fun s ↦ (transitionOp A t s).comp (Q s) (B_op s (z s))) (Ioc t T) :=
      hQ_int.mono_set Ioc_subset_Ioi_self
    have hQ_int2 : IntegrableOn
        (fun s ↦ (transitionOp A t s).comp (Q s) (B_op s (z s))) (Ioi T) :=
      hQ_int.mono_set (Ioi_subset_Ioi ht.2)
    have hP_part : ∫ s in Icc 0 t, ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖ ≤
        (∫ s in Icc 0 t, ‖(transitionOp A t s).comp (P s)‖ * v s) * Z₁ := by
      rw [← MeasureTheory.integral_mul_const]
      refine setIntegral_mono_on hP_int.norm (hGv_P.mul_const Z₁) measurableSet_Icc fun s hs ↦
        (hP_norm_bound hs.1 hs.2).trans (mul_le_mul_of_nonneg_left
          (le_csSup hZ₁_bdd ⟨s, ⟨hs.1, hs.2.trans ht.2⟩, rfl⟩)
          (mul_nonneg (norm_nonneg _) (hv_nn s hs.1)))
    have hQ_part1 : ∫ s in Ioc t T, ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖ ≤
        (∫ s in Ioi t, ‖(transitionOp A t s).comp (Q s)‖ * v s) * Z₁ := by
      have h1 : ∫ s in Ioc t T, ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖ ≤
          (∫ s in Ioc t T, ‖(transitionOp A t s).comp (Q s)‖ * v s) * Z₁ := by
        rw [← MeasureTheory.integral_mul_const]
        refine setIntegral_mono_on hQ_int1.norm
          ((hGv_Q.mono_set Ioc_subset_Ioi_self).mul_const Z₁) measurableSet_Ioc fun s hs ↦
          (hQ_norm_bound ht.1 hs.1.le).trans (mul_le_mul_of_nonneg_left
            (le_csSup hZ₁_bdd ⟨s, ⟨ht.1.trans hs.1.le, hs.2⟩, rfl⟩)
            (mul_nonneg (norm_nonneg _) (hv_nn s (ht.1.trans hs.1.le))))
      exact h1.trans (mul_le_mul_of_nonneg_right (setIntegral_mono_set hGv_Q
        (ae_restrict_of_forall_mem measurableSet_Ioi
          fun s hs ↦ mul_nonneg (norm_nonneg _) (hv_nn s (ht.1.trans hs.le)))
        (Eventually.of_forall fun _ hr ↦ Ioc_subset_Ioi_self hr)) hZ₁_nn)
    have hQ_part2 : ∫ s in Ioi T, ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖ ≤ δT * M₂ := by
      have hKv_IoiT : IntegrableOn (fun s ↦ K s * v s) (Ioi T) :=
        hKv_int.mono_set fun s hs ↦ hT.trans hs.le
      dsimp only [δT]
      rw [← MeasureTheory.integral_mul_const]
      refine setIntegral_mono_on hQ_int2.norm (hKv_IoiT.mul_const M₂) measurableSet_Ioi
        fun s hs ↦ ?_
      have hs0 : 0 ≤ s := hT.trans hs.le
      have hdiv_le : h s / h t ≤ h s / h T :=
        div_le_div_of_nonneg_left (hc1.pos_h hs0).le (hc1.pos_h hT)
          (hc1.antitoneOn_h ht.1 hT ht.2)
      calc ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖
          ≤ (‖(transitionOp A t s).comp (Q s)‖ * v s) * ‖z s‖ :=
            hQ_norm_bound ht.1 (ht.2.trans hs.le)
        _ ≤ ((K s * (h s / h T)) * v s) * ‖z s‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ((hc1.norm_comp_Q_le ht.1 (ht.2.trans hs.le)).trans
                (mul_le_mul_of_nonneg_left hdiv_le (hc1.nonneg_K hs0))) (hv_nn s hs0))
              (norm_nonneg _)
        _ = (K s * v s) * ((h s / h T) * ‖z s‖) := by ring
        _ ≤ (K s * v s) * M₂ :=
            mul_le_mul_of_nonneg_left (le_csSup hM₂_bdd ⟨s, hs.le, rfl⟩)
              (mul_nonneg (hc1.nonneg_K hs0) (hv_nn s hs0))
    have hQ_split : ∫ s in Ioi t, ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖ =
        (∫ s in Ioc t T, ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖) +
          ∫ s in Ioi T, ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖ := by
      rw [← Ioc_union_Ioi_eq_Ioi ht.2,
        setIntegral_union hdisj_Q measurableSet_Ioi hQ_int1.norm hQ_int2.norm]
    dsimp only
    rw [hzt]
    calc ‖(∫ s in Icc 0 t, (transitionOp A t s).comp (P s) (B_op s (z s))) -
            ∫ s in Ioi t, (transitionOp A t s).comp (Q s) (B_op s (z s))‖
        ≤ (∫ s in Icc 0 t, ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖) +
            ((∫ s in Ioc t T, ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖) +
              ∫ s in Ioi T, ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖) := by
          rw [← hQ_split]
          exact (norm_sub_le _ _).trans
            (add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _))
      _ ≤ ((∫ s in Icc 0 t, ‖(transitionOp A t s).comp (P s)‖ * v s) +
            (∫ s in Ioi t, ‖(transitionOp A t s).comp (Q s)‖ * v s)) * Z₁ + δT * M₂ := by
          linarith [hP_part, hQ_part1, hQ_part2]
      _ ≤ q' * Z₁ + δT * M₂ := by
          have hq_le : q ≤ q' := le_max_left q 0
          nlinarith [hGv_sum, hZ₁_nn]
  have hM₂_ineq : M₂ ≤ q' * Z₁ + δT * M₂ := by
    refine csSup_le ⟨(h T / h T) * ‖z T‖, T, le_rfl, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := hT.trans ht
    obtain ⟨hP_int, hQ_int, hzt⟩ := hgreen t ht0
    obtain ⟨hGv_P, _, hGv_sum⟩ := hc3.hasBoundedGreenIntegral t ht0
    have hGv_Q_nn : 0 ≤ ∫ s in Ioi t, ‖(transitionOp A t s).comp (Q s)‖ * v s :=
      setIntegral_nonneg measurableSet_Ioi fun s hs ↦
        mul_nonneg (norm_nonneg _) (hv_nn s (ht0.trans hs.le))
    have hratio_nn : 0 ≤ h t / h T := div_nonneg (hc1.pos_h ht0).le (hc1.pos_h hT).le
    have hratio_le_one : h t / h T ≤ 1 :=
      (div_le_one (hc1.pos_h hT)).mpr (hc1.antitoneOn_h hT ht0 ht)
    have hdisj_P : Disjoint (Icc 0 T) (Ioc T t) :=
      disjoint_left.mpr fun s hs1 hs2 ↦ not_lt_of_ge hs1.2 hs2.1
    have hP_int1 : IntegrableOn
        (fun s ↦ (transitionOp A t s).comp (P s) (B_op s (z s))) (Icc 0 T) :=
      hP_int.mono_set (Icc_subset_Icc_right ht)
    have hP_int2 : IntegrableOn
        (fun s ↦ (transitionOp A t s).comp (P s) (B_op s (z s))) (Ioc T t) :=
      hP_int.mono_set fun s hs ↦ ⟨hT.trans hs.1.le, hs.2⟩
    have hP_part1 : (h t / h T) *
          (∫ s in Icc 0 T, ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖) ≤ q' * Z₁ := by
      have h1 : ∫ s in Icc 0 T, ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖ ≤
          (∫ s in Icc 0 t, ‖(transitionOp A t s).comp (P s)‖ * v s) * Z₁ := by
        have h1a : ∫ s in Icc 0 T, ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖ ≤
            (∫ s in Icc 0 T, ‖(transitionOp A t s).comp (P s)‖ * v s) * Z₁ := by
          rw [← MeasureTheory.integral_mul_const]
          refine setIntegral_mono_on hP_int1.norm
            ((hGv_P.mono_set (Icc_subset_Icc_right ht)).mul_const Z₁) measurableSet_Icc
            fun s hs ↦ (hP_norm_bound hs.1 (hs.2.trans ht)).trans
              (mul_le_mul_of_nonneg_left (le_csSup hZ₁_bdd ⟨s, hs, rfl⟩)
                (mul_nonneg (norm_nonneg _) (hv_nn s hs.1)))
        exact h1a.trans (mul_le_mul_of_nonneg_right (setIntegral_mono_set hGv_P
          (ae_restrict_of_forall_mem measurableSet_Icc
            fun s hs ↦ mul_nonneg (norm_nonneg _) (hv_nn s hs.1))
          (Eventually.of_forall fun _ hr ↦ Icc_subset_Icc_right ht hr)) hZ₁_nn)
      have hP_le_q' : ∫ s in Icc 0 t, ‖(transitionOp A t s).comp (P s)‖ * v s ≤ q' := by
        linarith [hGv_sum, hGv_Q_nn, le_max_left q 0]
      have h1_nn : 0 ≤ ∫ s in Icc 0 T, ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖ :=
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
      exact (mul_le_mul hratio_le_one h1 h1_nn zero_le_one).trans
        (by rw [one_mul]; exact mul_le_mul_of_nonneg_right hP_le_q' hZ₁_nn)
    have hKv_IoiT : IntegrableOn (fun s ↦ K s * v s) (Ioi T) :=
      hKv_int.mono_set fun s hs ↦ hT.trans hs.le
    have hP_part2 : (h t / h T) *
          (∫ s in Ioc T t, ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖) ≤
        ∫ s in Ioc T t, (K s * v s) * M₂ := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on (hP_int2.norm.const_mul _)
        ((hKv_IoiT.mono_set Ioc_subset_Ioi_self).mul_const M₂) measurableSet_Ioc fun s hs ↦ ?_
      have hs0 : 0 ≤ s := hT.trans hs.1.le
      have hht_le_hs : h t ≤ h s := hc1.antitoneOn_h hs0 ht0 hs.2
      have hprod_div : (h t / h T) * (h t / h s) ≤ h s / h T := by
        have hd1 : h t / h T ≤ h s / h T :=
          div_le_div_of_nonneg_right hht_le_hs (hc1.pos_h hT).le
        have hd2 : h t / h s ≤ 1 := (div_le_one (hc1.pos_h hs0)).mpr hht_le_hs
        exact (mul_le_mul hd1 hd2 (div_nonneg (hc1.pos_h ht0).le (hc1.pos_h hs0).le)
          (div_nonneg (hc1.pos_h hs0).le (hc1.pos_h hT).le)).trans_eq (mul_one _)
      calc (h t / h T) * ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖
          ≤ (h t / h T) * ((‖(transitionOp A t s).comp (P s)‖ * v s) * ‖z s‖) :=
            mul_le_mul_of_nonneg_left (hP_norm_bound hs0 hs.2) hratio_nn
        _ ≤ (h t / h T) * (((K s * (h t / h s)) * v s) * ‖z s‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hc1.norm_comp_P_le hs0 hs.2) (hv_nn s hs0))
              (norm_nonneg _)) hratio_nn
        _ = (K s * v s * ‖z s‖) * ((h t / h T) * (h t / h s)) := by ring
        _ ≤ (K s * v s * ‖z s‖) * (h s / h T) :=
            mul_le_mul_of_nonneg_left hprod_div
              (mul_nonneg (mul_nonneg (hc1.nonneg_K hs0) (hv_nn s hs0)) (norm_nonneg _))
        _ = (K s * v s) * ((h s / h T) * ‖z s‖) := by ring
        _ ≤ (K s * v s) * M₂ :=
            mul_le_mul_of_nonneg_left (le_csSup hM₂_bdd ⟨s, hs.1.le, rfl⟩)
              (mul_nonneg (hc1.nonneg_K hs0) (hv_nn s hs0))
    have hQ_part : (h t / h T) *
          (∫ s in Ioi t, ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖) ≤
        ∫ s in Ioi t, (K s * v s) * M₂ := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on (hQ_int.norm.const_mul _)
        ((hKv_IoiT.mono_set (Ioi_subset_Ioi ht)).mul_const M₂) measurableSet_Ioi fun s hs ↦ ?_
      have hs0 : 0 ≤ s := ht0.trans hs.le
      have hht_ne : h t ≠ 0 := (hc1.pos_h ht0).ne'
      calc (h t / h T) * ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖
          ≤ (h t / h T) * ((‖(transitionOp A t s).comp (Q s)‖ * v s) * ‖z s‖) :=
            mul_le_mul_of_nonneg_left (hQ_norm_bound ht0 hs.le) hratio_nn
        _ ≤ (h t / h T) * (((K s * (h s / h t)) * v s) * ‖z s‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hc1.norm_comp_Q_le ht0 hs.le) (hv_nn s hs0))
              (norm_nonneg _)) hratio_nn
        _ = (K s * v s) * ((h s / h T) * ‖z s‖) := by field_simp
        _ ≤ (K s * v s) * M₂ :=
            mul_le_mul_of_nonneg_left (le_csSup hM₂_bdd ⟨s, ht.trans hs.le, rfl⟩)
              (mul_nonneg (hc1.nonneg_K hs0) (hv_nn s hs0))
    have hP_split : ∫ s in Icc 0 t, ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖ =
        (∫ s in Icc 0 T, ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖) +
          ∫ s in Ioc T t, ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖ := by
      rw [← Icc_union_Ioc_eq_Icc hT ht,
        setIntegral_union hdisj_P measurableSet_Ioc hP_int1.norm hP_int2.norm]
    have hdisj_tail : Disjoint (Ioc T t) (Ioi t) :=
      disjoint_left.mpr fun s hs1 hs2 ↦ not_lt_of_ge hs1.2 hs2
    have htail_sum : (∫ s in Ioc T t, (K s * v s) * M₂) +
        (∫ s in Ioi t, (K s * v s) * M₂) = δT * M₂ := by
      rw [← setIntegral_union hdisj_tail measurableSet_Ioi
        ((hKv_IoiT.mono_set Ioc_subset_Ioi_self).mul_const M₂)
        ((hKv_IoiT.mono_set (Ioi_subset_Ioi ht)).mul_const M₂),
        Ioc_union_Ioi_eq_Ioi ht, MeasureTheory.integral_mul_const]
    dsimp only
    rw [hzt]
    calc (h t / h T) *
            ‖(∫ s in Icc 0 t, (transitionOp A t s).comp (P s) (B_op s (z s))) -
              ∫ s in Ioi t, (transitionOp A t s).comp (Q s) (B_op s (z s))‖
        ≤ (h t / h T) *
            (((∫ s in Icc 0 T, ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖) +
                ∫ s in Ioc T t, ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖) +
              ∫ s in Ioi t, ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖) := by
          rw [← hP_split]
          exact mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans
              (add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)))
            hratio_nn
      _ = (h t / h T) * (∫ s in Icc 0 T, ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖) +
            ((h t / h T) * (∫ s in Ioc T t, ‖(transitionOp A t s).comp (P s) (B_op s (z s))‖) +
              (h t / h T) * (∫ s in Ioi t, ‖(transitionOp A t s).comp (Q s) (B_op s (z s))‖)) := by
          ring
      _ ≤ q' * Z₁ + ((∫ s in Ioc T t, (K s * v s) * M₂) +
            ∫ s in Ioi t, (K s * v s) * M₂) :=
          add_le_add hP_part1 (add_le_add hP_part2 hQ_part)
      _ = q' * Z₁ + δT * M₂ := by rw [htail_sum]
  have hM₂_zero : M₂ = 0 := by nlinarith [hq'_nn, hq'_lt, hδ_le, hδT_nn, hZ₁_nn, hM₂_nn,
    hZ₁_ineq, hM₂_ineq]
  have hZ₁_zero : Z₁ = 0 := by nlinarith [hq'_lt, hZ₁_nn, hZ₁_ineq, hM₂_zero]
  exact norm_le_zero_iff.mp ((le_csSup hZ₁_bdd ⟨0, ⟨le_rfl, hT⟩, rfl⟩).trans_eq hZ₁_zero)

end VariationalUniquenessHelpers

end Papers.arxiv_2107_06745

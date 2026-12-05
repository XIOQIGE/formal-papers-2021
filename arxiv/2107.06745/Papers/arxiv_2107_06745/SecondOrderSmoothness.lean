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

public import Papers.arxiv_2107_06745.SecondOrderSmoothnessBase

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential-Weight Corollaries and Nonuniform Dichotomy `C^2` Linearization

This module proves the exponential-weight specializations of the second-order variational bound
and the global `C^2`-topological equivalence theorem for systems admitting a nonuniform
exponential dichotomy on `[0, ∞)` (both in quantitative small-`ν` and existential small-`ν`
forms, together with the equal-exponent specialization `ε₀ = ε₁ = ε₂ = ε`), along with a formal
counterexample isolating the `ε₀ > ε₁ - λ` erratum in the published Theorem 5.8 (`main.tex` lines
772–794).

## Main declarations

- `Papers.«arxiv-2107.06745».norm_iteratedFDeriv_two_quasilinearSol_le_exp`,
  `Papers.«arxiv-2107.06745».norm_iteratedFDeriv_two_quasilinearSol_le_exp_of_eq`:
  exponential-weight specializations of the forward second-order Grönwall bound for
  `2 (M + ν) ≠ ε₂` and the resonant case `2 (M + ν) = ε₂`.
- `Papers.«arxiv-2107.06745».isContDiffTopologicallyEquivalentOn_two_of_nonuniformExpDichotomy`,
  `Papers.«arxiv-2107.06745».exists_isContDiffEquiv_two_of_nonuniformExpDichotomy`,
  `Papers.«arxiv-2107.06745».exists_isContDiffEquiv_two_of_nonuniformExpDichotomy_same_eps`:
  repaired global `C^2`-topological equivalence theorems under a nonuniform exponential dichotomy
  `(K(s) = C e^{ε₁ s}, h(s) = e^{-λ s})` with `ε₁ ≤ ε₀`, `M < λ`, `3 M < λ + ε₂`, and
  `2 M < λ + ε₂ - ε₁` (plus the explicit quantitative smallness bounds on `ν`).
- `Papers.«arxiv-2107.06745».not_isContDiffTopologicallyEquivalentOn_two_of_lt_exp_decay`:
  counterexample proving that the published condition `ε₁ - λ < ε₀` in Theorem 5.8 (`main.tex`
  lines 772–794) does not imply `C^2` (or even `C^0`) topological equivalence when `ε₀ < ε₁`.

## Source correspondence

Corresponds to Section 5 (Corollary 5.7, Theorem 5.8, and Remark 5.9, lines 754–825) of
`main.tex` (`arXiv:2107.06745v1`):
- Corollary 5.7 (`\label{245}`, lines 754–769):
  `Papers.«arxiv-2107.06745».norm_iteratedFDeriv_two_quasilinearSol_le_exp`,
  `Papers.«arxiv-2107.06745».norm_iteratedFDeriv_two_quasilinearSol_le_exp_of_eq`.
- Theorem 5.8 (lines 772–820):
  `Papers.«arxiv-2107.06745».isContDiffTopologicallyEquivalentOn_two_of_nonuniformExpDichotomy`,
  `Papers.«arxiv-2107.06745».exists_isContDiffEquiv_two_of_nonuniformExpDichotomy`,
  `Papers.«arxiv-2107.06745».not_isContDiffTopologicallyEquivalentOn_two_of_lt_exp_decay`.
- Remark 5.9 (lines 822–824):
  `Papers.«arxiv-2107.06745».exists_isContDiffEquiv_two_of_nonuniformExpDichotomy_same_eps`.

## Formalization Notes

- In Corollary 5.7 (`\label{245}`, `main.tex` lines 754–766), the rational expression with
  denominator `2 (M + ν) - ε₂` requires `2 (M + ν) ≠ ε₂` and `0 ≤ ε₁` (so that
  `ν e^{-ε₁ r} ≤ ν` for `r ≥ 0`); the resonant case `2 (M + ν) = ε₂` is proved separately in
  `norm_iteratedFDeriv_two_quasilinearSol_le_exp_of_eq`.
- In Theorem 5.8 (`main.tex` lines 772–794), the hypothesis `ε₀ > ε₁ - λ` inherited from
  Corollary 4.6 (`\label{228}`) is insufficient for `(\ref{c2})` to hold uniformly in `t ≥ 0`
  when `ε₀ < ε₁`; `not_isContDiffTopologicallyEquivalentOn_two_of_lt_exp_decay` exhibits an
  explicit counterexample satisfying all published hypotheses of Theorem 5.8 (including
  `M < λ`, `3 M < λ + ε₂`, `2 M < λ + ε₂ - ε₁`, `ε₀ > ε₁ - λ`, and `‖∂²_u f‖ = 0`) that is not
  even `C^0`-topologically equivalent on `[0, ∞)`. Replacing `ε₀ > ε₁ - λ` by `ε₁ ≤ ε₀` repairs
  Theorem 5.8 (`exists_isContDiffEquiv_two_of_nonuniformExpDichotomy`) and Remark 5.9
  (`exists_isContDiffEquiv_two_of_nonuniformExpDichotomy_same_eps`), where the proof handles both
  `2 (M + ν) ≠ ε₂` and `2 (M + ν) = ε₂` uniformly without dividing by `2 (M + ν) - ε₂`.
- In Theorem 5.8 (`main.tex` line 782), the Lipschitz condition `(\ref{229})` on `∂_u f(s, ·)` is
  equivalent (for `C^2` maps `f(s, ·)`) to `‖∂²_u f(s, u)‖ ≤ ζ e^{-ε₂ s}`, and
  `HasSpatialSmoothness f 2` additionally encodes the joint continuity of
  `(t, u) ↦ ∂^k_u f(t, u)` (`k ≤ 2`) and boundedness of `∂_u f(t, ·)` required by `(c4)`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2107_06745

/-! ### 1. Exponential-Weight Second-Order Grönwall Bounds (Corollary 5.7) -/

section ExponentialGronwall

private lemma integral_norm_add_exp_le {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M nu eps₁ : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M) (hnu : 0 ≤ nu) (heps₁ : 0 ≤ eps₁)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ q in a..b, (‖A q‖ + nu * Real.exp (-(eps₁ * q))) ≤ (b - a) * (M + nu) := by
  have hc_ww : ContinuousOn (fun q ↦ ‖A q‖ + nu * Real.exp (-(eps₁ * q))) (Icc a b) :=
    (hA.continuousOn.norm.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).add
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg)).continuousOn
  calc ∫ q in a..b, (‖A q‖ + nu * Real.exp (-(eps₁ * q)))
      ≤ ∫ _ in a..b, (M + nu) := by
        refine intervalIntegral.integral_mono_on hab
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hc_ww.integrableOn_Icc)
          intervalIntegrable_const fun q hq ↦ ?_
        have hq0 : 0 ≤ q := ha.trans hq.1
        have hv_le : nu * Real.exp (-(eps₁ * q)) ≤ nu := by
          calc nu * Real.exp (-(eps₁ * q)) ≤ nu * 1 :=
                mul_le_mul_of_nonneg_left
                  (Real.exp_le_one_iff.mpr (by nlinarith [heps₁, hq0])) hnu
            _ = nu := mul_one _
        exact add_le_add (hA.norm_le hq0) hv_le
    _ = (b - a) * (M + nu) := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]

private lemma intervalIntegrable_exp_second_order_weight {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M nu eps₁ zeta eps₂ : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    {τ s : ℝ} (hτ : 0 ≤ τ) (hτs : τ ≤ s) :
    IntervalIntegrable
      (fun r ↦ zeta * Real.exp (-(eps₂ * r)) *
        Real.exp (2 * ∫ q in τ..r, (‖A q‖ + nu * Real.exp (-(eps₁ * q))))) volume τ s := by
  have hc_ww : IntegrableOn (fun q ↦ ‖A q‖ + nu * Real.exp (-(eps₁ * q))) (uIcc τ s) := by
    rw [uIcc_of_le hτs]
    exact ((hA.continuousOn.norm.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ))).add
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg)).continuousOn).integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval hc_ww
  rw [uIcc_of_le hτs] at hprim
  have hc_tot : ContinuousOn
      (fun r ↦ zeta * Real.exp (-(eps₂ * r)) *
        Real.exp (2 * ∫ q in τ..r, (‖A q‖ + nu * Real.exp (-(eps₁ * q))))) (Icc τ s) :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg)).continuousOn).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hprim))
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hτs).mpr hc_tot.integrableOn_Icc

/-- Exponential-weight specialization of the forward second-order Grönwall bound when
`v(s) = ν e^{-ε₁ s}`, `V(s) = ζ e^{-ε₂ s}`, `0 ≤ ε₁`, and `2 (M + ν) ≠ ε₂`. -/
theorem norm_iteratedFDeriv_two_quasilinearSol_le_exp {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M nu eps₁ zeta eps₂ : ℝ} {u K h : ℝ → ℝ} {p q : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u (fun s ↦ nu * Real.exp (-(eps₁ * s))))
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q (fun s ↦ nu * Real.exp (-(eps₁ * s))) q)
    (hc4 : HasSpatialSmoothness f 2)
    (hnu : 0 ≤ nu) (hzeta : 0 ≤ zeta) (heps₁ : 0 ≤ eps₁)
    (hne : 2 * (M + nu) ≠ eps₂)
    (hV_bd : ∀ s ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f s) y‖ ≤ zeta * Real.exp (-(eps₂ * s)))
    {τ s : ℝ} (hτ : 0 ≤ τ) (hτs : τ ≤ s) (η : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ ≤
      zeta * Real.exp (-3 * τ * (M + nu)) / (2 * (M + nu) - eps₂) *
        (Real.exp ((3 * (M + nu) - eps₂) * s) -
          Real.exp ((2 * (M + nu) - eps₂) * τ + (M + nu) * s)) := by
  let v : ℝ → ℝ := fun r ↦ nu * Real.exp (-(eps₁ * r))
  let V : ℝ → ℝ := fun r ↦ zeta * Real.exp (-(eps₂ * r))
  have hV_nn : ∀ r ≥ 0, 0 ≤ V r := fun r _ ↦ mul_nonneg hzeta (Real.exp_nonneg _)
  have hV_loc : ∀ b ≥ 0, IntegrableOn V (Icc 0 b) := fun b _ ↦
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg)).continuousOn.integrableOn_Icc
  have hbase := norm_iteratedFDeriv_two_quasilinearSol_le hA hf hc1 hc2 hc3 hc4
    hV_nn hV_loc hV_bd hτ hτs η
  let c : ℝ := 2 * (M + nu) - eps₂
  have hc_ne : c ≠ 0 := sub_ne_zero.mpr hne
  have hint_lhs := intervalIntegrable_exp_second_order_weight (nu := nu) (eps₁ := eps₁)
    (zeta := zeta) (eps₂ := eps₂) hA hτ hτs
  have hint_rhs : IntervalIntegrable
      (fun r ↦ zeta * Real.exp (-2 * τ * (M + nu)) * Real.exp (c * r)) volume τ s :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint_le : ∫ r in τ..s, V r * Real.exp (2 * ∫ q in τ..r, (‖A q‖ + v q)) ≤
      zeta * Real.exp (-2 * τ * (M + nu)) * ((Real.exp (c * s) - Real.exp (c * τ)) / c) := by
    have hmono : ∫ r in τ..s, V r * Real.exp (2 * ∫ q in τ..r, (‖A q‖ + v q)) ≤
        ∫ r in τ..s, zeta * Real.exp (-2 * τ * (M + nu)) * Real.exp (c * r) := by
      refine intervalIntegral.integral_mono_on hτs hint_lhs hint_rhs fun r hr ↦ ?_
      have hww := integral_norm_add_exp_le hA hnu heps₁ hτ hr.1
      calc V r * Real.exp (2 * ∫ q in τ..r, (‖A q‖ + v q))
          ≤ (zeta * Real.exp (-(eps₂ * r))) * Real.exp (2 * ((r - τ) * (M + nu))) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith [hww]))
              (mul_nonneg hzeta (Real.exp_nonneg _))
        _ = zeta * Real.exp (-2 * τ * (M + nu)) * Real.exp (c * r) := by
            rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
            congr 2; dsimp only [c]; ring
    have hexp_val : ∫ r in τ..s, Real.exp (c * r) =
        (Real.exp (c * s) - Real.exp (c * τ)) / c := by
      have hd : ∀ r ∈ uIcc τ s, HasDerivAt (fun q ↦ Real.exp (c * q) / c)
          (Real.exp (c * r)) r := fun r _ ↦ by
        have h1 := (((hasDerivAt_id r).const_mul c).exp).div_const c
        refine h1.congr_deriv ?_
        have hmul : Real.exp (c * r) * (c * 1) / c = Real.exp (c * r) := by
          rw [mul_one, mul_div_cancel_right₀ _ hc_ne]
        simpa only [id_eq] using hmul
      have hii : IntervalIntegrable (fun r ↦ Real.exp (c * r)) volume τ s :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii, sub_div]
    calc _ ≤ ∫ r in τ..s, zeta * Real.exp (-2 * τ * (M + nu)) * Real.exp (c * r) := hmono
      _ = zeta * Real.exp (-2 * τ * (M + nu)) * ((Real.exp (c * s) - Real.exp (c * τ)) / c) := by
          rw [intervalIntegral.integral_const_mul, hexp_val]
  refine hbase.trans ?_
  calc Real.exp (∫ r in τ..s, (‖A r‖ + v r)) *
          ∫ r in τ..s, V r * Real.exp (2 * ∫ q in τ..r, (‖A q‖ + v q))
      ≤ Real.exp ((s - τ) * (M + nu)) *
          (zeta * Real.exp (-2 * τ * (M + nu)) * ((Real.exp (c * s) - Real.exp (c * τ)) / c)) :=
        mul_le_mul (Real.exp_le_exp.mpr (integral_norm_add_exp_le hA hnu heps₁ hτ hτs)) hint_le
          (intervalIntegral.integral_nonneg hτs fun r hr ↦
            mul_nonneg (hV_nn r (hτ.trans hr.1)) (Real.exp_nonneg _))
          (Real.exp_nonneg _)
    _ = zeta * Real.exp (-3 * τ * (M + nu)) / c *
          (Real.exp ((3 * (M + nu) - eps₂) * s) -
            Real.exp ((2 * (M + nu) - eps₂) * τ + (M + nu) * s)) := by
        have he1 : Real.exp ((s - τ) * (M + nu)) * Real.exp (-2 * τ * (M + nu)) =
            Real.exp (-3 * τ * (M + nu)) * Real.exp ((M + nu) * s) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have he2 : Real.exp ((M + nu) * s) * Real.exp (c * s) =
            Real.exp ((3 * (M + nu) - eps₂) * s) := by
          rw [← Real.exp_add]; congr 1; dsimp only [c]; ring
        have he3 : Real.exp ((M + nu) * s) * Real.exp (c * τ) =
            Real.exp ((2 * (M + nu) - eps₂) * τ + (M + nu) * s) := by
          rw [← Real.exp_add]; congr 1; dsimp only [c]; ring
        calc Real.exp ((s - τ) * (M + nu)) *
              (zeta * Real.exp (-2 * τ * (M + nu)) * ((Real.exp (c * s) - Real.exp (c * τ)) / c))
            = zeta * (Real.exp ((s - τ) * (M + nu)) * Real.exp (-2 * τ * (M + nu))) / c *
                (Real.exp (c * s) - Real.exp (c * τ)) := by ring
          _ = zeta * Real.exp (-3 * τ * (M + nu)) / c *
                (Real.exp ((M + nu) * s) * Real.exp (c * s) -
                  Real.exp ((M + nu) * s) * Real.exp (c * τ)) := by rw [he1]; ring
          _ = _ := by rw [he2, he3]

/-- Resonant companion to `norm_iteratedFDeriv_two_quasilinearSol_le_exp` when
`2 (M + ν) = ε₂`. -/
theorem norm_iteratedFDeriv_two_quasilinearSol_le_exp_of_eq {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M nu eps₁ zeta eps₂ : ℝ} {u K h : ℝ → ℝ} {p q : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hf : IsBoundedLipschitzPerturbation f u (fun s ↦ nu * Real.exp (-(eps₁ * s))))
    (hc1 : HasNonuniformDichotomy A P Q K h)
    (hc2 : HasBoundedGreenIntegral A P Q u p)
    (hc3 : HasContractiveGreenIntegral A P Q (fun s ↦ nu * Real.exp (-(eps₁ * s))) q)
    (hc4 : HasSpatialSmoothness f 2)
    (hnu : 0 ≤ nu) (hzeta : 0 ≤ zeta) (heps₁ : 0 ≤ eps₁)
    (heq : 2 * (M + nu) = eps₂)
    (hV_bd : ∀ s ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f s) y‖ ≤ zeta * Real.exp (-(eps₂ * s)))
    {τ s : ℝ} (hτ : 0 ≤ τ) (hτs : τ ≤ s) (η : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ ≤
      zeta * (s - τ) * Real.exp ((s - τ) * (M + nu)) := by
  let v : ℝ → ℝ := fun r ↦ nu * Real.exp (-(eps₁ * r))
  let V : ℝ → ℝ := fun r ↦ zeta * Real.exp (-(eps₂ * r))
  have hV_nn : ∀ r ≥ 0, 0 ≤ V r := fun r _ ↦ mul_nonneg hzeta (Real.exp_nonneg _)
  have hV_loc : ∀ b ≥ 0, IntegrableOn V (Icc 0 b) := fun b _ ↦
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg)).continuousOn.integrableOn_Icc
  have hbase := norm_iteratedFDeriv_two_quasilinearSol_le hA hf hc1 hc2 hc3 hc4
    hV_nn hV_loc hV_bd hτ hτs η
  have hint_lhs := intervalIntegrable_exp_second_order_weight (nu := nu) (eps₁ := eps₁)
    (zeta := zeta) (eps₂ := eps₂) hA hτ hτs
  have hint_le : ∫ r in τ..s, V r * Real.exp (2 * ∫ q in τ..r, (‖A q‖ + v q)) ≤
      zeta * (s - τ) := by
    calc ∫ r in τ..s, V r * Real.exp (2 * ∫ q in τ..r, (‖A q‖ + v q))
        ≤ ∫ _ in τ..s, zeta := by
          refine intervalIntegral.integral_mono_on hτs hint_lhs intervalIntegrable_const
            fun r hr ↦ ?_
          have hexp_le1 : Real.exp (-(eps₂ * r)) * Real.exp (2 * ∫ q in τ..r, (‖A q‖ + v q)) ≤
              1 := by
            rw [← Real.exp_add, Real.exp_le_one_iff]
            have h1 := integral_norm_add_exp_le hA hnu heps₁ hτ hr.1
            have hM_nn : 0 ≤ M + nu := add_nonneg hA.pos.le hnu
            have hstep : 2 * ∫ q in τ..r, (‖A q‖ + v q) ≤ eps₂ * r - 2 * τ * (M + nu) := by
              dsimp only [v]
              rw [← heq]
              linarith [h1]
            have hτM : 0 ≤ 2 * τ * (M + nu) := mul_nonneg (mul_nonneg zero_le_two hτ) hM_nn
            linarith
          calc V r * Real.exp (2 * ∫ q in τ..r, (‖A q‖ + v q))
              = zeta * (Real.exp (-(eps₂ * r)) * Real.exp (2 * ∫ q in τ..r, (‖A q‖ + v q))) := by
                dsimp only [V]; ring
            _ ≤ zeta * 1 := mul_le_mul_of_nonneg_left hexp_le1 hzeta
            _ = zeta := mul_one _
      _ = zeta * (s - τ) := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  refine hbase.trans ?_
  calc Real.exp (∫ r in τ..s, (‖A r‖ + v r)) *
          ∫ r in τ..s, V r * Real.exp (2 * ∫ q in τ..r, (‖A q‖ + v q))
      ≤ Real.exp ((s - τ) * (M + nu)) * (zeta * (s - τ)) :=
        mul_le_mul (Real.exp_le_exp.mpr (integral_norm_add_exp_le hA hnu heps₁ hτ hτs)) hint_le
          (intervalIntegral.integral_nonneg hτs fun r hr ↦
            mul_nonneg (hV_nn r (hτ.trans hr.1)) (Real.exp_nonneg _))
          (Real.exp_nonneg _)
    _ = zeta * (s - τ) * Real.exp ((s - τ) * (M + nu)) := by ring

end ExponentialGronwall

/-! ### 2. Nonuniform Exponential Dichotomy `C^2` Theorems (Theorem 5.8 and Remark 5.9) -/

section NonuniformExpDichotomyC2

private lemma integrableOn_exp_neg_mul_tail {a c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-(c * s))) (Ici a) := by
  have hi : IntegrableOn (fun s : ℝ ↦ Real.exp (-c * s)) (Ioi a) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) a
  have heq : (fun s : ℝ ↦ Real.exp (-(c * s))) = (fun s : ℝ ↦ Real.exp (-c * s)) := by
    ext s; ring_nf
  rw [heq]
  exact hi.congr_set_ae Ioi_ae_eq_Ici.symm

private lemma integrableOn_exp_mul_Icc_Ioi_aux {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 < lam) :
    (IntegrableOn (fun s ↦ Real.exp (-(lam * (t - s)))) (Icc 0 t) ∧
      ∫ s in Icc 0 t, Real.exp (-(lam * (t - s))) ≤ 1 / lam) ∧
    (IntegrableOn (fun s ↦ Real.exp (-(lam * (s - t)))) (Ioi t) ∧
      ∫ s in Ioi t, Real.exp (-(lam * (s - t))) = 1 / lam) := by
  have hP_cont : ContinuousOn (fun s ↦ Real.exp (-(lam * (t - s)))) (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)).neg
      ).continuousOn
  have hP_int : IntegrableOn (fun s ↦ Real.exp (-(lam * (t - s)))) (Icc 0 t) :=
    hP_cont.integrableOn_Icc
  have hP_val : ∫ s in Icc 0 t, Real.exp (-(lam * (t - s))) ≤ 1 / lam := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
    have hderiv : ∀ s ∈ uIcc 0 t,
        HasDerivAt (fun r ↦ Real.exp (-(lam * (t - r))) / lam)
          (Real.exp (-(lam * (t - s)))) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r ↦ -(lam * (t - r))) lam s := by
        have hsub : HasDerivAt (fun r ↦ t - r) (-1) s := (hasDerivAt_id s).const_sub t
        exact ((hsub.const_mul lam).neg).congr_deriv (by ring)
      have h2 := (h1.exp).div_const lam
      exact h2.congr_deriv (by rw [mul_div_cancel_right₀ _ hlam.ne'])
    have hii : IntervalIntegrable (fun s ↦ Real.exp (-(lam * (t - s)))) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hP_int
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hii]
    have hsub_t : t - t = 0 := sub_self t
    have hsub_0 : t - 0 = t := sub_zero t
    rw [hsub_t, hsub_0, mul_zero, neg_zero, Real.exp_zero]
    have hnn : 0 ≤ Real.exp (-(lam * t)) / lam := div_nonneg (Real.exp_nonneg _) hlam.le
    linarith
  have hQ_eq : (fun s ↦ Real.exp (-(lam * (s - t)))) =
      fun s ↦ Real.exp (lam * t) * Real.exp (-lam * s) := by
    ext s; rw [← Real.exp_add]; congr 1; ring
  have hQ_base : IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s)) (Ioi t) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) t
  have hQ_int : IntegrableOn (fun s ↦ Real.exp (-(lam * (s - t)))) (Ioi t) := by
    rw [hQ_eq]; exact hQ_base.const_mul _
  have hQ_val : ∫ s in Ioi t, Real.exp (-(lam * (s - t))) = 1 / lam := by
    rw [hQ_eq, MeasureTheory.integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) t]
    have hexp : Real.exp (lam * t) * Real.exp (-lam * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (lam * t) * (-Real.exp (-lam * t) / -lam)
        = (Real.exp (lam * t) * Real.exp (-lam * t)) / lam := by ring
      _ = 1 / lam := by rw [hexp]
  exact ⟨⟨hP_int, hP_val⟩, ⟨hQ_int, hQ_val⟩⟩

private lemma continuousOn_primitive_Ici_aux {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Ici 0))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ContinuousOn (fun s ↦ ∫ r in τ..s, w r) (Ici τ) := by
  intro s hs
  have hsτ : τ ≤ s := hs
  have hint : IntegrableOn w (uIcc τ (s + 1)) := by
    rw [uIcc_of_le (by linarith)]
    exact (hw_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ))).integrableOn_Icc
  have hpc := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le (by linarith)] at hpc
  have hmem : Icc τ (s + 1) ∈ 𝓝[Ici τ] s := by
    rcases hsτ.eq_or_lt with rfl | hlt
    · exact Icc_mem_nhdsGE (by norm_num)
    · exact nhdsWithin_le_nhds (Icc_mem_nhds hlt (by linarith))
  exact (hpc s ⟨hsτ, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- **Repaired Theorem 5.8 (quantitative small-`ν` version)**: under a nonuniform exponential
dichotomy `K(s) = C e^{ε₁ s}`, `h(s) = e^{-λ s}` (`C, λ > 0`, `ε₁ ≥ 0`) with
`‖f(s, u)‖ ≤ κ e^{-ε₀ s}`, `‖f(s, y₁) - f(s, y₂)‖ ≤ ν e^{-ε₁ s} ‖y₁ - y₂‖`,
`‖∂²_u f(s, u)‖ ≤ ζ e^{-ε₂ s}`, and `(c4)` for `r = 2`, if `ε₁ ≤ ε₀`, `2 C ν < λ`, `M + ν < λ`,
`3 (M + ν) < λ + ε₂`, and `2 (M + ν) < λ + ε₂ - ε₁`, then `x' = A(t) x` and
`y' = A(t) y + f(t, y)` are `C^2`-topologically equivalent on `[0, ∞)`. -/
theorem isContDiffTopologicallyEquivalentOn_two_of_nonuniformExpDichotomy {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {M C lam eps₀ eps₁ eps₂ kappa nu zeta : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hC : 0 < C) (hlam : 0 < lam)
    (heps₁ : 0 ≤ eps₁) (heps_le : eps₁ ≤ eps₀)
    (hkappa : 0 ≤ kappa) (hnu : 0 ≤ nu) (hzeta : 0 ≤ zeta)
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hP_bd : ∀ t s, 0 ≤ s → s ≤ t →
      ‖(transitionOp A t s).comp (P s)‖ ≤ C * Real.exp (-(lam * (t - s)) + eps₁ * s))
    (hQ_bd : ∀ t s, 0 ≤ t → t ≤ s →
      ‖(transitionOp A t s).comp (Q s)‖ ≤ C * Real.exp (-(lam * (s - t)) + eps₁ * s))
    (hf : IsBoundedLipschitzPerturbation f
      (fun s ↦ kappa * Real.exp (-(eps₀ * s))) (fun s ↦ nu * Real.exp (-(eps₁ * s))))
    (hc4 : HasSpatialSmoothness f 2)
    (hV_bd : ∀ s ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f s) y‖ ≤ zeta * Real.exp (-(eps₂ * s)))
    (hq : 2 * C * nu < lam)
    (hgap1 : M + nu < lam)
    (hgap2 : 3 * (M + nu) < lam + eps₂)
    (hgap3 : 2 * (M + nu) < lam + eps₂ - eps₁) :
    IsContDiffTopologicallyEquivalentOn A f 2 := by
  let K : ℝ → ℝ := fun s ↦ C * Real.exp (eps₁ * s)
  let h : ℝ → ℝ := fun s ↦ Real.exp (-(lam * s))
  let u : ℝ → ℝ := fun s ↦ kappa * Real.exp (-(eps₀ * s))
  let v : ℝ → ℝ := fun s ↦ nu * Real.exp (-(eps₁ * s))
  let V : ℝ → ℝ := fun s ↦ zeta * Real.exp (-(eps₂ * s))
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
        dsimp only [K, h]; rw [← Real.exp_sub, mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hdiv]; exact hP_bd t s hs hst
    · intro t s ht hts
      have hdiv : K s * (h s / h t) = C * Real.exp (-(lam * (s - t)) + eps₁ * s) := by
        dsimp only [K, h]; rw [← Real.exp_sub, mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hdiv]; exact hQ_bd t s ht hts
  have hgreen_bound : ∀ {c₀ eps : ℝ}, 0 ≤ c₀ → eps₁ ≤ eps →
      HasBoundedGreenIntegral A P Q (fun s ↦ c₀ * Real.exp (-(eps * s))) (2 * C * c₀ / lam) := by
    intro c₀ eps hc₀ heps t ht
    obtain ⟨⟨hI_P, hL_P⟩, ⟨hI_Q, hL_Q⟩⟩ := integrableOn_exp_mul_Icc_Ioi_aux ht hlam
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
            rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [heps, hs.1]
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
            rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [heps, hs0]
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
        (C * c₀) * (1 / lam) :=
      ((setIntegral_mono_on hP_int (hI_P.const_mul _) measurableSet_Icc hP_le_pt).trans_eq
        (MeasureTheory.integral_const_mul _ _)).trans
        (mul_le_mul_of_nonneg_left hL_P (mul_nonneg hC.le hc₀))
    have hQ_sum : ∫ s in Ioi t,
          ‖(transitionOp A t s).comp (Q s)‖ * (c₀ * Real.exp (-(eps * s))) ≤
        (C * c₀) * (1 / lam) :=
      ((setIntegral_mono_on hQ_int (hI_Q.const_mul _) measurableSet_Ioi hQ_le_pt).trans_eq
        (MeasureTheory.integral_const_mul _ _)).trans_eq (by rw [hL_Q])
    linarith [hP_sum, hQ_sum, show (C * c₀) * (1 / lam) + (C * c₀) * (1 / lam) =
      2 * C * c₀ / lam by ring]
  have hc2 : HasBoundedGreenIntegral A P Q u (2 * C * kappa / lam) :=
    hgreen_bound hkappa heps_le
  have hc3 : HasContractiveGreenIntegral A P Q v (2 * C * nu / lam) :=
    ⟨(div_lt_one hlam).mpr hq, hgreen_bound hnu le_rfl⟩
  have hv_c0 : ContinuousOn v (Ici 0) :=
    continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg).continuousOn
  have hV_c0 : ContinuousOn V (Ici 0) :=
    continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg).continuousOn
  have hc5 : HasIntegrableGrowthBound A K h v := by
    intro τ hτ
    have hrate : 0 < lam - (M + nu) := by linarith
    have h_tail := integrableOn_exp_neg_mul_tail (a := τ) hrate
    let Cτ := C * nu * Real.exp (-(M + nu) * τ)
    have h_cont : ContinuousOn
        (fun s ↦ K s * h s * v s * Real.exp (∫ r in τ..s, (‖A r‖ + v r))) (Ici τ) :=
      (((hc1.continuousOn_K.mono (Ici_subset_Ici.mpr hτ)).mul
        (hc1.continuousOn_h.mono (Ici_subset_Ici.mpr hτ))).mul
        (hv_c0.mono (Ici_subset_Ici.mpr hτ))).mul
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_primitive_Ici_aux (hA.continuousOn.norm.add hv_c0) hτ))
    refine (h_tail.const_mul Cτ).mono' (h_cont.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hsτ : τ ≤ s := hs
    have hnn : 0 ≤ K s * h s * v s * Real.exp (∫ r in τ..s, (‖A r‖ + v r)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le (Real.exp_nonneg _)) (Real.exp_nonneg _))
        (mul_nonneg hnu (Real.exp_nonneg _))) (Real.exp_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    have hint_le := integral_norm_add_exp_le hA hnu heps₁ hτ hsτ
    calc K s * h s * v s * Real.exp (∫ r in τ..s, (‖A r‖ + v r))
        ≤ K s * h s * v s * Real.exp ((s - τ) * (M + nu)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le)
            (mul_nonneg (mul_nonneg (mul_nonneg hC.le (Real.exp_nonneg _)) (Real.exp_nonneg _))
              (mul_nonneg hnu (Real.exp_nonneg _)))
      _ = Cτ * Real.exp (-((lam - (M + nu)) * s)) := by
          dsimp only [K, h, v, Cτ]
          calc C * Real.exp (eps₁ * s) * Real.exp (-(lam * s)) * (nu * Real.exp (-(eps₁ * s))) *
                  Real.exp ((s - τ) * (M + nu))
              = (C * nu) * (Real.exp (eps₁ * s) * Real.exp (-(lam * s)) *
                  Real.exp (-(eps₁ * s)) * Real.exp ((s - τ) * (M + nu))) := by ring
            _ = (C * nu) * Real.exp (-(M + nu) * τ + -((lam - (M + nu)) * s)) := by
                rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
            _ = (C * nu) * (Real.exp (-(M + nu) * τ) * Real.exp (-((lam - (M + nu)) * s))) := by
                rw [Real.exp_add]
            _ = _ := by ring
  have hV_nn : ∀ s ≥ 0, 0 ≤ V s := fun s _ ↦ mul_nonneg hzeta (Real.exp_nonneg _)
  have hV_loc : ∀ b ≥ 0, IntegrableOn V (Icc 0 b) := fun b _ ↦
    (hV_c0.mono Icc_subset_Ici_self).integrableOn_Icc
  let pi : ℝ → ℝ → ℝ := fun τ s ↦
    Real.exp (∫ r in τ..s, (‖A r‖ + v r)) *
      ∫ r in τ..s, V r * Real.exp (2 * ∫ q in τ..r, (‖A q‖ + v q))
  have hpi_nn : ∀ τ ≥ 0, ∀ s ≥ τ, 0 ≤ pi τ s := fun τ hτ s hs ↦
    mul_nonneg (Real.exp_nonneg _)
      (intervalIntegral.integral_nonneg hs fun r hr ↦
        mul_nonneg (hV_nn r (hτ.trans hr.1)) (Real.exp_nonneg _))
  have hpi_bd : ∀ τ ≥ 0, ∀ s ≥ τ, ∀ η,
      ‖iteratedFDeriv ℝ 2 (fun ζ ↦ quasilinearSol A f τ ζ s) η‖ ≤ pi τ s := fun τ hτ s hs η ↦
    norm_iteratedFDeriv_two_quasilinearSol_le hA hf hc1 hc2 hc3 hc4 hV_nn hV_loc hV_bd hτ hs η
  have h223 : ∀ τ ≥ 0, IntegrableOn
      (fun s ↦ K s * h s *
        (pi τ s * v s + V s * (Real.exp (∫ r in τ..s, (‖A r‖ + v r))) ^ 2)) (Ici τ) := by
    intro τ hτ
    have h_prim_ww : ContinuousOn (fun s ↦ ∫ r in τ..s, (‖A r‖ + v r)) (Ici τ) :=
      continuousOn_primitive_Ici_aux (hA.continuousOn.norm.add hv_c0) hτ
    have h_inner_cont : ContinuousOn
        (fun r ↦ V r * Real.exp (2 * ∫ q in τ..r, (‖A q‖ + v q))) (Ici τ) :=
      (hV_c0.mono (Ici_subset_Ici.mpr hτ)).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul h_prim_ww))
    have hpi_cont : ContinuousOn (pi τ) (Ici τ) := by
      have h_prim_in : ContinuousOn
          (fun s ↦ ∫ r in τ..s, V r * Real.exp (2 * ∫ q in τ..r, (‖A q‖ + v q))) (Ici τ) := by
        intro s hs
        have hsτ : τ ≤ s := hs
        have hint : IntegrableOn (fun r ↦ V r * Real.exp (2 * ∫ q in τ..r, (‖A q‖ + v q)))
            (uIcc τ (s + 1)) := by
          rw [uIcc_of_le (by linarith)]
          exact (h_inner_cont.mono Icc_subset_Ici_self).integrableOn_Icc
        have hpc := intervalIntegral.continuousOn_primitive_interval hint
        rw [uIcc_of_le (by linarith)] at hpc
        have hmem : Icc τ (s + 1) ∈ 𝓝[Ici τ] s := by
          rcases hsτ.eq_or_lt with rfl | hlt
          · exact Icc_mem_nhdsGE (by norm_num)
          · exact nhdsWithin_le_nhds (Icc_mem_nhds hlt (by linarith))
        exact (hpc s ⟨hsτ, by linarith⟩).mono_of_mem_nhdsWithin hmem
      exact (Real.continuous_exp.comp_continuousOn h_prim_ww).mul h_prim_in
    have h_term2_int : IntegrableOn
        (fun s ↦ K s * h s * (V s * (Real.exp (∫ r in τ..s, (‖A r‖ + v r))) ^ 2)) (Ici τ) := by
      have hrate : 0 < lam + eps₂ - (2 * (M + nu) + eps₁) := by linarith
      have h_tail := integrableOn_exp_neg_mul_tail (a := τ) hrate
      let D₂ := C * zeta * Real.exp (-2 * τ * (M + nu))
      have hmeas2 : AEStronglyMeasurable
          (fun s ↦ K s * h s * (V s * (Real.exp (∫ r in τ..s, (‖A r‖ + v r))) ^ 2))
          (volume.restrict (Ici τ)) :=
        (((hc1.continuousOn_K.mono (Ici_subset_Ici.mpr hτ)).mul
          (hc1.continuousOn_h.mono (Ici_subset_Ici.mpr hτ))).mul
          ((hV_c0.mono (Ici_subset_Ici.mpr hτ)).mul
            ((Real.continuous_exp.comp_continuousOn h_prim_ww).pow 2))).aestronglyMeasurable
          measurableSet_Ici
      refine (h_tail.const_mul D₂).mono' hmeas2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      have hsτ : τ ≤ s := hs
      have hnn : 0 ≤ K s * h s * (V s * (Real.exp (∫ r in τ..s, (‖A r‖ + v r))) ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg hC.le (Real.exp_nonneg _)) (Real.exp_nonneg _))
          (mul_nonneg (hV_nn s (hτ.trans hsτ)) (sq_nonneg _))
      rw [Real.norm_of_nonneg hnn]
      have hint_le := integral_norm_add_exp_le hA hnu heps₁ hτ hsτ
      have hsq_le : (Real.exp (∫ r in τ..s, (‖A r‖ + v r))) ^ 2 ≤
          Real.exp (2 * ((s - τ) * (M + nu))) := by
        rw [sq, ← Real.exp_add, ← two_mul]
        exact Real.exp_le_exp.mpr (by linarith)
      calc K s * h s * (V s * (Real.exp (∫ r in τ..s, (‖A r‖ + v r))) ^ 2)
          ≤ K s * h s * (V s * Real.exp (2 * ((s - τ) * (M + nu)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsq_le (hV_nn s (hτ.trans hsτ)))
              (mul_nonneg (mul_nonneg hC.le (Real.exp_nonneg _)) (Real.exp_nonneg _))
        _ = D₂ * Real.exp (-((lam + eps₂ - (2 * (M + nu) + eps₁)) * s)) := by
            dsimp only [K, h, V, D₂]
            calc C * Real.exp (eps₁ * s) * Real.exp (-(lam * s)) *
                    (zeta * Real.exp (-(eps₂ * s)) * Real.exp (2 * ((s - τ) * (M + nu))))
                = (C * zeta) * (Real.exp (eps₁ * s) * Real.exp (-(lam * s)) *
                    Real.exp (-(eps₂ * s)) * Real.exp (2 * ((s - τ) * (M + nu)))) := by ring
              _ = (C * zeta) * Real.exp (-2 * τ * (M + nu) +
                    -((lam + eps₂ - (2 * (M + nu) + eps₁)) * s)) := by
                  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
              _ = (C * zeta) * (Real.exp (-2 * τ * (M + nu)) *
                    Real.exp (-((lam + eps₂ - (2 * (M + nu) + eps₁)) * s))) := by rw [Real.exp_add]
              _ = _ := by ring
    have h_term1_int : IntegrableOn (fun s ↦ K s * h s * (pi τ s * v s)) (Ici τ) := by
      have hmeas1 : AEStronglyMeasurable (fun s ↦ K s * h s * (pi τ s * v s))
          (volume.restrict (Ici τ)) :=
        (((hc1.continuousOn_K.mono (Ici_subset_Ici.mpr hτ)).mul
          (hc1.continuousOn_h.mono (Ici_subset_Ici.mpr hτ))).mul
          (hpi_cont.mul (hv_c0.mono (Ici_subset_Ici.mpr hτ)))).aestronglyMeasurable
          measurableSet_Ici
      have hrate_exact : 0 < lam - (M + nu) - max (2 * (M + nu) - eps₂) 0 := by
        rcases le_total (2 * (M + nu) - eps₂) 0 with hle | hge
        · rw [max_eq_right hle]; linarith
        · rw [max_eq_left hge]; linarith
      set δ' := min ((lam - (M + nu) - max (2 * (M + nu) - eps₂) 0) / 2) 1
      have hδ'_pos : 0 < δ' := lt_min (by linarith) zero_lt_one
      set β := max (2 * (M + nu) - eps₂) 0 + δ'
      have hβ_pos : 0 < β := by
        have h0 : 0 ≤ max (2 * (M + nu) - eps₂) 0 := le_max_right _ _
        linarith
      have hrate_β : 0 < lam - (M + nu) - β := by
        have h1 : δ' ≤ (lam - (M + nu) - max (2 * (M + nu) - eps₂) 0) / 2 := min_le_left _ _
        dsimp only [β]; linarith
      have h_tail := integrableOn_exp_neg_mul_tail (a := τ) hrate_β
      let D₁ := C * nu * (zeta * Real.exp (-2 * τ * (M + nu)) / β) * Real.exp (-(M + nu) * τ)
      refine (h_tail.const_mul D₁).mono' hmeas1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      have hsτ : τ ≤ s := hs
      have hnn : 0 ≤ K s * h s * (pi τ s * v s) :=
        mul_nonneg (mul_nonneg (mul_nonneg hC.le (Real.exp_nonneg _)) (Real.exp_nonneg _))
          (mul_nonneg (hpi_nn τ hτ s hsτ) (mul_nonneg hnu (Real.exp_nonneg _)))
      rw [Real.norm_of_nonneg hnn]
      have hpi_le : pi τ s ≤ (zeta * Real.exp (-2 * τ * (M + nu)) / β) *
          Real.exp ((s - τ) * (M + nu)) * Real.exp (β * s) := by
        have hint_lhs := intervalIntegrable_exp_second_order_weight (nu := nu) (eps₁ := eps₁)
          (zeta := zeta) (eps₂ := eps₂) hA hτ hsτ
        have hint_rhs : IntervalIntegrable
            (fun r ↦ zeta * Real.exp (-2 * τ * (M + nu)) * Real.exp (β * r)) volume τ s :=
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable _ _
        have hmono : ∫ r in τ..s, V r * Real.exp (2 * ∫ q in τ..r, (‖A q‖ + v q)) ≤
            ∫ r in τ..s, zeta * Real.exp (-2 * τ * (M + nu)) * Real.exp (β * r) := by
          refine intervalIntegral.integral_mono_on hsτ hint_lhs hint_rhs fun r hr ↦ ?_
          have hr0 : 0 ≤ r := hτ.trans hr.1
          have hww := integral_norm_add_exp_le hA hnu heps₁ hτ hr.1
          have hc_le_β : 2 * (M + nu) - eps₂ ≤ β :=
            (le_max_left _ _).trans (le_add_of_nonneg_right hδ'_pos.le)
          calc V r * Real.exp (2 * ∫ q in τ..r, (‖A q‖ + v q))
              ≤ (zeta * Real.exp (-(eps₂ * r))) * Real.exp (2 * ((r - τ) * (M + nu))) :=
                mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (by linarith [hww]))
                  (mul_nonneg hzeta (Real.exp_nonneg _))
            _ = zeta * Real.exp (-2 * τ * (M + nu)) * Real.exp ((2 * (M + nu) - eps₂) * r) := by
                rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
            _ ≤ zeta * Real.exp (-2 * τ * (M + nu)) * Real.exp (β * r) :=
                mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc_le_β hr0))
                  (mul_nonneg hzeta (Real.exp_nonneg _))
        have hexp_val : ∫ r in τ..s, Real.exp (β * r) ≤ Real.exp (β * s) / β := by
          have hd : ∀ r ∈ uIcc τ s, HasDerivAt (fun q ↦ Real.exp (β * q) / β)
              (Real.exp (β * r)) r := fun r _ ↦ by
            have h1 := (((hasDerivAt_id r).const_mul β).exp).div_const β
            refine h1.congr_deriv ?_
            have hmul : Real.exp (β * r) * (β * 1) / β = Real.exp (β * r) := by
              rw [mul_one, mul_div_cancel_right₀ _ hβ_pos.ne']
            simpa only [id_eq] using hmul
          have hii : IntervalIntegrable (fun r ↦ Real.exp (β * r)) volume τ s :=
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii]
          linarith [div_nonneg (Real.exp_nonneg (β * τ)) hβ_pos.le]
        have hint_le : ∫ r in τ..s, V r * Real.exp (2 * ∫ q in τ..r, (‖A q‖ + v q)) ≤
            (zeta * Real.exp (-2 * τ * (M + nu)) / β) * Real.exp (β * s) := by
          calc _ ≤ ∫ r in τ..s, zeta * Real.exp (-2 * τ * (M + nu)) * Real.exp (β * r) := hmono
            _ = zeta * Real.exp (-2 * τ * (M + nu)) * ∫ r in τ..s, Real.exp (β * r) :=
                intervalIntegral.integral_const_mul _ _
            _ ≤ zeta * Real.exp (-2 * τ * (M + nu)) * (Real.exp (β * s) / β) :=
                mul_le_mul_of_nonneg_left hexp_val (mul_nonneg hzeta (Real.exp_nonneg _))
            _ = (zeta * Real.exp (-2 * τ * (M + nu)) / β) * Real.exp (β * s) := by ring
        calc pi τ s ≤ Real.exp ((s - τ) * (M + nu)) *
                ((zeta * Real.exp (-2 * τ * (M + nu)) / β) * Real.exp (β * s)) :=
              mul_le_mul (Real.exp_le_exp.mpr (integral_norm_add_exp_le hA hnu heps₁ hτ hsτ))
                hint_le
                (intervalIntegral.integral_nonneg hsτ fun r hr ↦
                  mul_nonneg (hV_nn r (hτ.trans hr.1)) (Real.exp_nonneg _))
                (Real.exp_nonneg _)
          _ = (zeta * Real.exp (-2 * τ * (M + nu)) / β) *
                Real.exp ((s - τ) * (M + nu)) * Real.exp (β * s) := by ring
      calc K s * h s * (pi τ s * v s)
          ≤ K s * h s * (((zeta * Real.exp (-2 * τ * (M + nu)) / β) *
              Real.exp ((s - τ) * (M + nu)) * Real.exp (β * s)) * v s) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpi_le (mul_nonneg hnu (Real.exp_nonneg _)))
              (mul_nonneg (mul_nonneg hC.le (Real.exp_nonneg _)) (Real.exp_nonneg _))
        _ = D₁ * Real.exp (-((lam - (M + nu) - β) * s)) := by
            dsimp only [K, h, v, D₁]
            calc C * Real.exp (eps₁ * s) * Real.exp (-(lam * s)) *
                    (zeta * Real.exp (-2 * τ * (M + nu)) / β * Real.exp ((s - τ) * (M + nu)) *
                      Real.exp (β * s) * (nu * Real.exp (-(eps₁ * s))))
                = (C * nu * (zeta * Real.exp (-2 * τ * (M + nu)) / β)) *
                    (Real.exp (eps₁ * s) * Real.exp (-(lam * s)) * Real.exp ((s - τ) * (M + nu)) *
                      Real.exp (β * s) * Real.exp (-(eps₁ * s))) := by ring
              _ = (C * nu * (zeta * Real.exp (-2 * τ * (M + nu)) / β)) *
                    Real.exp (-(M + nu) * τ + -((lam - (M + nu) - β) * s)) := by
                  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
                  congr 2; ring
              _ = (C * nu * (zeta * Real.exp (-2 * τ * (M + nu)) / β)) *
                    (Real.exp (-(M + nu) * τ) * Real.exp (-((lam - (M + nu) - β) * s))) := by
                  rw [Real.exp_add]
              _ = _ := by ring
    exact (h_term1_int.add h_term2_int).congr_fun
      (fun s _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ici
  exact isContDiffTopologicallyEquivalentOn_two hA hf hc1 hc2 hc3 hc4 hc5 hV_nn hV_loc hpi_nn
    hV_bd hpi_bd h223

/-- **Repaired Theorem 5.8 (existential small-`ν` version)**: under a nonuniform exponential
dichotomy `K(s) = C e^{ε₁ s}`, `h(s) = e^{-λ s}` (`C, λ > 0`, `ε₁ ≥ 0`) with `ε₁ ≤ ε₀`, `M < λ`,
`3 M < λ + ε₂`, and `2 M < λ + ε₂ - ε₁`, there exists `ν₀ > 0` such that every `C^2` perturbation
`f` satisfying `‖f(s, u)‖ ≤ κ e^{-ε₀ s}`, `‖f(s, y₁) - f(s, y₂)‖ ≤ ν e^{-ε₁ s} ‖y₁ - y₂‖`, and
`‖∂²_u f(s, u)‖ ≤ ζ e^{-ε₂ s}` with `0 ≤ ν < ν₀` yields `C^2`-topological equivalence on
`[0, ∞)`. -/
theorem exists_isContDiffEquiv_two_of_nonuniformExpDichotomy {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M C lam eps₀ eps₁ eps₂ kappa zeta : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hC : 0 < C) (hlam : 0 < lam)
    (heps₁ : 0 ≤ eps₁) (heps_le : eps₁ ≤ eps₀)
    (hkappa : 0 ≤ kappa) (hzeta : 0 ≤ zeta)
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hP_bd : ∀ t s, 0 ≤ s → s ≤ t →
      ‖(transitionOp A t s).comp (P s)‖ ≤ C * Real.exp (-(lam * (t - s)) + eps₁ * s))
    (hQ_bd : ∀ t s, 0 ≤ t → t ≤ s →
      ‖(transitionOp A t s).comp (Q s)‖ ≤ C * Real.exp (-(lam * (s - t)) + eps₁ * s))
    (hM_lt : M < lam)
    (h3M : 3 * M < lam + eps₂)
    (h2M : 2 * M < lam + eps₂ - eps₁) :
    ∃ nu₀ > 0, ∀ {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {nu : ℝ},
      0 ≤ nu → nu < nu₀ →
      IsBoundedLipschitzPerturbation f
        (fun s ↦ kappa * Real.exp (-(eps₀ * s))) (fun s ↦ nu * Real.exp (-(eps₁ * s))) →
      HasSpatialSmoothness f 2 →
      (∀ s ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f s) y‖ ≤ zeta * Real.exp (-(eps₂ * s))) →
      IsContDiffTopologicallyEquivalentOn A f 2 := by
  let nu₀ : ℝ :=
    min (min (lam - M) (lam / (2 * C)))
      (min ((lam + eps₂ - 3 * M) / 3) ((lam + eps₂ - eps₁ - 2 * M) / 2))
  have hnu₀_pos : 0 < nu₀ :=
    lt_min
      (lt_min (sub_pos.mpr hM_lt) (div_pos hlam (by positivity)))
      (lt_min (by linarith) (by linarith))
  refine ⟨nu₀, hnu₀_pos, fun {f nu} hnu hnu_lt hf hc4 hV_bd ↦ ?_⟩
  have h1 : nu < lam - M :=
    lt_of_lt_of_le hnu_lt ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : nu < lam / (2 * C) :=
    lt_of_lt_of_le hnu_lt ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : nu < (lam + eps₂ - 3 * M) / 3 :=
    lt_of_lt_of_le hnu_lt ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : nu < (lam + eps₂ - eps₁ - 2 * M) / 2 :=
    lt_of_lt_of_le hnu_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hq : 2 * C * nu < lam := (lt_div_iff₀' (by positivity : 0 < 2 * C)).mp h2
  exact isContDiffTopologicallyEquivalentOn_two_of_nonuniformExpDichotomy hA hC hlam heps₁
    heps_le hkappa hnu hzeta hPQ hP_bd hQ_bd hf hc4 hV_bd hq
    (by linarith) (by linarith) (by linarith)

/-- **Repaired Remark 5.9 (`ε₀ = ε₁ = ε₂ = ε`)**: when all three decay rates equal `ε ≥ 0`, the
spectral-gap conditions of Theorem 5.8 reduce to `2 M < λ` and `3 M < λ + ε` (with `ε ≤ ε`
automatic), yielding `C^2`-topological equivalence on `[0, ∞)` for sufficiently small `ν ≥ 0`. -/
theorem exists_isContDiffEquiv_two_of_nonuniformExpDichotomy_same_eps {d : ℕ}
    {A P Q : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M C lam eps kappa zeta : ℝ}
    (hA : IsUniformlyBoundedNonsingular A M)
    (hC : 0 < C) (hlam : 0 < lam) (heps : 0 ≤ eps)
    (hkappa : 0 ≤ kappa) (hzeta : 0 ≤ zeta)
    (hPQ : AreInvariantComplementaryProjectors A P Q)
    (hP_bd : ∀ t s, 0 ≤ s → s ≤ t →
      ‖(transitionOp A t s).comp (P s)‖ ≤ C * Real.exp (-(lam * (t - s)) + eps * s))
    (hQ_bd : ∀ t s, 0 ≤ t → t ≤ s →
      ‖(transitionOp A t s).comp (Q s)‖ ≤ C * Real.exp (-(lam * (s - t)) + eps * s))
    (h2M : 2 * M < lam)
    (h3M : 3 * M < lam + eps) :
    ∃ nu₀ > 0, ∀ {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {nu : ℝ},
      0 ≤ nu → nu < nu₀ →
      IsBoundedLipschitzPerturbation f
        (fun s ↦ kappa * Real.exp (-(eps * s))) (fun s ↦ nu * Real.exp (-(eps * s))) →
      HasSpatialSmoothness f 2 →
      (∀ s ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f s) y‖ ≤ zeta * Real.exp (-(eps * s))) →
      IsContDiffTopologicallyEquivalentOn A f 2 :=
  exists_isContDiffEquiv_two_of_nonuniformExpDichotomy hA hC hlam heps le_rfl
    hkappa hzeta hPQ hP_bd hQ_bd (by linarith [hA.pos]) h3M (by linarith)

end NonuniformExpDichotomyC2

/-! ### 3. Counterexample to the Published `ε₀ > ε₁ - λ` Hypothesis in Theorem 5.8 -/

section Theorem58Erratum

/-- **Theorem 5.8 counterexample when `ε₀ < ε₁`**: there exist `A, P, Q, f` on `ℝ²` and
`M, C, λ, ε₀, ε₁, ε₂, κ, ζ > 0` satisfying every published hypothesis of Theorem 5.8 (`main.tex`
lines 772–794) — including `M < λ`, `3 M < λ + ε₂`, `2 M < λ + ε₂ - ε₁`, `ε₁ - λ < ε₀`,
`‖f(s, u)‖ ≤ κ e^{-ε₀ s}`, `‖∂_u f(s, u)‖ ≤ ν e^{-ε₁ s}` for all `ν > 0`, and
`‖∂²_u f(s, u)‖ ≤ ζ e^{-ε₂ s}` — except `ε₁ ≤ ε₀`, yet `x' = A(t) x` and `y' = A(t) y + f(t, y)`
are NOT even `C^0`-topologically equivalent on `[0, ∞)` (hence not `C^2`-topologically
equivalent). -/
theorem not_isContDiffTopologicallyEquivalentOn_two_of_lt_exp_decay :
    ∃ (A P Q : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (M C lam eps₀ eps₁ eps₂ kappa zeta : ℝ),
      IsUniformlyBoundedNonsingular A M ∧
      0 < C ∧ 0 < lam ∧ 0 < eps₁ ∧ 0 < eps₂ ∧ 0 < kappa ∧ 0 < zeta ∧
      M < lam ∧ eps₁ - lam < eps₀ ∧ eps₀ < eps₁ ∧
      3 * M < lam + eps₂ ∧ 2 * M < lam + eps₂ - eps₁ ∧
      HasNonuniformDichotomy A P Q (fun s ↦ C * Real.exp (eps₁ * s))
        (fun s ↦ Real.exp (-(lam * s))) ∧
      (∀ nu > 0, IsBoundedLipschitzPerturbation f
        (fun s ↦ kappa * Real.exp (-(eps₀ * s))) (fun s ↦ nu * Real.exp (-(eps₁ * s)))) ∧
      HasSpatialSmoothness f 2 ∧
      (∀ s ≥ 0, ∀ y, ‖iteratedFDeriv ℝ 2 (f s) y‖ ≤ zeta * Real.exp (-(eps₂ * s))) ∧
      ¬ IsContDiffTopologicallyEquivalentOn A f 2 := by
  obtain ⟨A, P, Q, f, M, C, lam, eps₀, eps₁, kappa, hA, hC, hlam, heps₁, hkappa, hMlam, heps0,
    heps_lt, hc1, hf_lip, hc4_1, hnot⟩ := not_isTopologicallyEquivalentOn_of_lt_exp_decay
  let eps₂ : ℝ := max (max (3 * M - lam + 1) (2 * M + eps₁ - lam + 1)) 1
  have heps₂_pos : 0 < eps₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h3M : 3 * M < lam + eps₂ := by
    have h1 : 3 * M - lam + 1 ≤ eps₂ := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have h2M : 2 * M < lam + eps₂ - eps₁ := by
    have h1 : 2 * M + eps₁ - lam + 1 ≤ eps₂ := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hf_const : ∀ s ≥ 0, ∀ y₁ y₂, f s y₁ = f s y₂ := fun s hs y₁ y₂ ↦ by
    have h0 : ‖f s y₁ - f s y₂‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      by_cases hy : y₁ = y₂
      · subst hy; simp [hε.le]
      · have hny : 0 < ‖y₁ - y₂‖ := norm_sub_pos_iff.mpr hy
        let nu : ℝ := ε / (‖y₁ - y₂‖ * Real.exp (-(eps₁ * s)))
        have hnu : 0 < nu := div_pos hε (mul_pos hny (Real.exp_pos _))
        have hbd := (hf_lip nu hnu).norm_sub_le hs y₁ y₂
        have heq : nu * Real.exp (-(eps₁ * s)) * ‖y₁ - y₂‖ = ε := by
          dsimp only [nu]
          have hne : ‖y₁ - y₂‖ * Real.exp (-(eps₁ * s)) ≠ 0 :=
            ne_of_gt (mul_pos hny (Real.exp_pos _))
          field_simp [hne]
        linarith [hbd, heq]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have hf_iter2 : ∀ s ≥ 0, ∀ y, iteratedFDeriv ℝ 2 (f s) y = 0 := fun s hs y ↦ by
    have hfun : f s = fun _ ↦ f s 0 := funext fun z ↦ hf_const s hs z 0
    rw [hfun, iteratedFDeriv_const_of_ne (by decide)]
    rfl
  have hc4_2 : HasSpatialSmoothness f 2 := by
    refine ⟨by norm_num, fun t ht ↦ ?_, fun k hk ↦ ?_, fun t ht ↦ hc4_1.bddAbove_norm_fderiv ht⟩
    · have hfun : f t = fun _ ↦ f t 0 := funext fun z ↦ hf_const t ht z 0
      rw [hfun]; exact contDiff_const
    · rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact hc4_1.continuousOn_iteratedFDeriv (Nat.lt_succ_iff.mp hlt)
      · exact continuousOn_const.congr fun p hp ↦ hf_iter2 p.1 hp.1 p.2
  refine ⟨A, P, Q, f, M, C, lam, eps₀, eps₁, eps₂, kappa, 1, hA, hC, hlam, heps₁, heps₂_pos, hkappa,
    zero_lt_one, hMlam, heps0, heps_lt, h3M, h2M, hc1, hf_lip, hc4_2, fun s hs y ↦ ?_, fun h2 ↦ ?_⟩
  · rw [hf_iter2 s hs y, norm_zero, one_mul]; exact Real.exp_nonneg _
  · rcases h2 with ⟨H, _, htop, _⟩
    exact hnot ⟨H, htop⟩

end Theorem58Erratum

end Papers.arxiv_2107_06745

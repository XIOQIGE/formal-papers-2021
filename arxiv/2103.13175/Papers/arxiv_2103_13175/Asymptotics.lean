module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Broda, António Machiavelo, Nelma
   Moreira, Rogério Reis, "On the Uniform Distribution of Regular Expressions",
   arXiv:2103.13175v1, https://arxiv.org/abs/2103.13175v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2103_13175.Singularity

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Algebra.Polynomial.Splits

/-!
# Analytic Generating Functions `B_k(z)`, `R_k(z)` and Theorems 3 & 4

This module constructs the explicit holomorphic square roots `sqrtPsi k`, `sqrtDelta k`, and
`sqrtP k` on their indented discs, defines the analytic generating functions `B_analytic k` and
`R_analytic k`, proves exact Taylor-coefficient agreement with `bCount k n` and `rCount k n`, and
proves Equation (2) (`eq_znB`), Theorem 3 (`thm_asymt_Rk`), and Theorem 4 (`thm_asymt_ratio`) of
`main.tex` (`arXiv:2103.13175`).

## Main definitions

* `sqrtPsi k`, `sqrtDelta k`, `sqrtP k` — explicit analytic square roots on `ball 0 R_k` and the
  indented discs around `η_k` and `ρ_k`.
* `B_analytic k`, `R_analytic k` — analytic generating functions for standard regular expressions
  and regular expressions avoiding `Σ*` in unions.

## Main results

* `taylorCoeff_B_analytic`, `taylorCoeff_R_analytic` — exact Taylor-coefficient match with
  `bCount k n` and `rCount k n`.
* `eq_znB` — Equation (2) (`main.tex:399`).
* `thm_asymt_Rk` — Theorem 3 (`thm:asymt_Rk`, `main.tex:655-661`).
* `thm_asymt_ratio` — Theorem 4 (`thm:asymt_ratio`, `main.tex:663-673`) and
  `thm_asymt_ratio_tendsto_zero`.
-/

public section

open Asymptotics Complex Filter Metric Polynomial Set
open scoped Topology Real BigOperators

namespace Papers.arxiv_2103_13175

/-! ### Explicit Holomorphic Square Roots `sqrtPsi`, `sqrtDelta`, and `sqrtP` -/

/-- Holomorphic square root `sqrtPsi k` of `psiPoly k` on `ball 0 (radR k)`, constructed explicitly
from the complex roots of `psiPoly k` via `Polynomial.Splits.eq_prod_roots_of_coeff_zero_eq_one`. -/
public noncomputable def sqrtPsi (k : ℕ) (z : ℂ) : ℂ :=
  ((psiPoly k).roots.map fun α : ℂ ↦ (1 - z / α) ^ (1 / 2 : ℂ)).prod

/-- Every complex root `α` of `psiPoly k` satisfies `radR k < ‖α‖`. -/
public lemma norm_gt_radR_of_mem_psiPoly_roots {k : ℕ} (hk : 1 ≤ k) {α : ℂ}
    (hα : α ∈ (psiPoly k).roots) : radR k < ‖α‖ := by
  have hne_poly : psiPoly k ≠ 0 := by
    intro h0; have := psiPoly_eval_zero hk; simp [h0] at this
  have hroot : (psiPoly k).eval α = 0 := (Polynomial.mem_roots hne_poly).mp hα
  by_contra hle
  push Not at hle
  exact psiPoly_ne_zero_on_closedBall hk (mem_closedBall_zero_iff.mpr hle) hroot

/-- `sqrtPsi k 0 = 1`. -/
public lemma sqrtPsi_zero (k : ℕ) : sqrtPsi k 0 = 1 := by
  simp [sqrtPsi]

/-- `(sqrtPsi k z)^2 = (psiPoly k).eval z` everywhere on `ℂ` (for `k ≥ 1`). -/
public theorem sqrtPsi_sq {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    (sqrtPsi k z) ^ 2 = (psiPoly k).eval z := by
  have hcoeff0 : (psiPoly k).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact psiPoly_eval_zero hk
  have hsplit := Polynomial.Splits.eq_prod_roots_of_coeff_zero_eq_one
    (IsAlgClosed.splits (psiPoly k)) hcoeff0
  have hev := congr_arg (Polynomial.eval z) hsplit
  rw [Polynomial.eval_multiset_prod, Multiset.map_map] at hev
  rw [hev, sqrtPsi, ← Multiset.prod_map_pow]
  congr 1
  refine Multiset.map_congr rfl fun α _ ↦ ?_
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [cpow_half_sq, div_eq_mul_inv, mul_comm z α⁻¹]

/-- `sqrtPsi k` is holomorphic on `ball 0 (radR k)`. -/
public theorem differentiableOn_sqrtPsi {k : ℕ} (hk : 1 ≤ k) :
    DifferentiableOn ℂ (sqrtPsi k) (Metric.ball 0 (radR k)) := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  have hfactor : ∀ α ∈ (psiPoly k).roots,
      DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w / α) ^ (1 / 2 : ℂ)) z := by
    intro α hα
    have hα_gt := norm_gt_radR_of_mem_psiPoly_roots hk hα
    have hα_pos : 0 < ‖α‖ := lt_trans (radR_pos k) hα_gt
    have hz_lt : ‖z‖ < radR k := mem_ball_zero_iff.mp hz
    have hdiv_lt : ‖z / α‖ < 1 := by
      rw [norm_div, div_lt_one hα_pos]
      exact lt_trans hz_lt hα_gt
    have hslit : 1 - z / α ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      have hre_le : (z / α).re ≤ ‖z / α‖ := Complex.re_le_norm _
      simp only [sub_re, one_re]
      linarith
    exact ((differentiableAt_const 1).sub (differentiableAt_id.div_const α)).cpow_const hslit
  have hprod : ∀ m : Multiset ℂ,
      (∀ α ∈ m, DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w / α) ^ (1 / 2 : ℂ)) z) →
      DifferentiableAt ℂ (fun w : ℂ ↦ (m.map fun α ↦ (1 - w / α) ^ (1 / 2 : ℂ)).prod) z := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; simp [differentiableAt_const]
    | cons a s ih =>
      intro hm
      have ha := hm a (Multiset.mem_cons_self a s)
      have hs := ih fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb)
      have hmul : DifferentiableAt ℂ
          (fun w : ℂ ↦ (1 - w / a) ^ (1 / 2 : ℂ) *
            (s.map fun α ↦ (1 - w / α) ^ (1 / 2 : ℂ)).prod) z := ha.mul hs
      simpa only [Multiset.map_cons, Multiset.prod_cons] using hmul
  exact hprod _ hfactor

/-- On `[0, η_k]`, `sqrtPsi k (x : ℂ)` is real and equals `Real.sqrt (psiReal k x)`. -/
public theorem sqrtPsi_ofReal_on_Icc {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (eta k)) :
    sqrtPsi k (x : ℂ) = (Real.sqrt (psiReal k x) : ℂ) := by
  have hsub : Set.Icc (0 : ℝ) (eta k) ⊆ (fun y : ℝ ↦ (y : ℂ)) ⁻¹' Metric.ball (0 : ℂ) (radR k) := by
    intro y hy
    rw [Set.mem_preimage, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hy.1]
    exact lt_of_le_of_lt hy.2 (eta_mem_Ioo hk).2
  have hpsi_eq : psiReal k = fun y : ℝ ↦ ((psiPoly k).eval (y : ℂ)).re := by
    funext y
    rw [psiPoly_eval_ofReal hk y, Complex.ofReal_re]
  have hcont : ContinuousOn (fun y : ℝ ↦ sqrtPsi k (y : ℂ) / (Real.sqrt (psiReal k y) : ℂ))
      (Set.Icc 0 (eta k)) := by
    refine ContinuousOn.div
      ((differentiableOn_sqrtPsi hk).continuousOn.comp Complex.continuous_ofReal.continuousOn hsub)
      (Complex.continuous_ofReal.continuousOn.comp
        (Real.continuous_sqrt.continuousOn.comp
          (by
            rw [hpsi_eq]
            exact (Complex.continuous_re.comp ((psiPoly k).continuous.comp
              Complex.continuous_ofReal)).continuousOn)
          (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _))
      (fun y hy ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr
        (psiReal_pos_on_Icc hk hy))))
  have hpm : ∀ y ∈ Set.Icc (0 : ℝ) (eta k),
      (sqrtPsi k (y : ℂ) / (Real.sqrt (psiReal k y) : ℂ)) = 1 ∨
      (sqrtPsi k (y : ℂ) / (Real.sqrt (psiReal k y) : ℂ)) = -1 := by
    intro y hy
    have hsq : (sqrtPsi k (y : ℂ) / (Real.sqrt (psiReal k y) : ℂ)) ^ 2 = 1 := by
      rw [div_pow, sqrtPsi_sq hk (y : ℂ), psiPoly_eval_ofReal hk y, ← Complex.ofReal_pow,
        Real.sq_sqrt (le_of_lt (psiReal_pos_on_Icc hk hy)),
        div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt (psiReal_pos_on_Icc hk hy)))]
    exact sq_eq_one_iff.mp hsq
  have hre_cont : ContinuousOn
      (fun y : ℝ ↦ (sqrtPsi k (y : ℂ) / (Real.sqrt (psiReal k y) : ℂ)).re)
      (Set.Icc 0 (eta k)) := Complex.continuous_re.continuousOn.comp hcont (Set.mapsTo_univ _ _)
  have hval0 : (sqrtPsi k (0 : ℂ) / (Real.sqrt (psiReal k 0) : ℂ)).re = 1 := by
    have h0 : psiReal k 0 = 1 := by
      have h := psiPoly_eval_zero hk
      rw [← Complex.ofReal_zero, psiPoly_eval_ofReal hk 0] at h
      exact Complex.ofReal_injective h
    simp [sqrtPsi_zero, h0]
  have hq1 : sqrtPsi k (x : ℂ) / (Real.sqrt (psiReal k x) : ℂ) = 1 := by
    rcases hpm x hx with h1 | hm1
    · exact h1
    · exfalso
      have hxre : (sqrtPsi k (x : ℂ) / (Real.sqrt (psiReal k x) : ℂ)).re = -1 := by
        rw [hm1]; simp
      have h0_in : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
      rw [← hxre, ← hval0] at h0_in
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx.1
        (hre_cont.mono (Set.Icc_subset_Icc_right hx.2)) h0_in
      dsimp only at hy0
      rcases hpm y ⟨hy.1, le_trans hy.2 hx.2⟩ with h1 | h2
      · rw [h1, Complex.one_re] at hy0; norm_num at hy0
      · rw [h2, Complex.neg_re, Complex.one_re] at hy0; norm_num at hy0
  have hden : (Real.sqrt (psiReal k x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (psiReal_pos_on_Icc hk hx)))
  exact (div_eq_one_iff_eq hden).mp hq1

/-- Explicit analytic square root `√Δ_k(z) = (1 - z / η_k)^(1/2) * sqrtPsi k z` on
`deltaDomain (eta k) (radR k / eta k) φ`. -/
public noncomputable def sqrtDelta (k : ℕ) (z : ℂ) : ℂ :=
  (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ) * sqrtPsi k z

/-- Product factorization `sqrtDelta k z = (1 - z / η_k)^(1/2) * sqrtPsi k z`. -/
public lemma sqrtDelta_eq_mul (k : ℕ) (z : ℂ) :
    sqrtDelta k z = (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ) * sqrtPsi k z := by rfl

/-- `sqrtDelta k 0 = 1`. -/
public lemma sqrtDelta_zero (k : ℕ) : sqrtDelta k 0 = 1 := by
  simp [sqrtDelta, sqrtPsi_zero]

/-- `sqrtDelta k (eta k) = 0`. -/
public lemma sqrtDelta_eta {k : ℕ} (hk : 1 ≤ k) : sqrtDelta k (eta k : ℂ) = 0 := by
  have hη : (eta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (eta_pos hk))
  simp [sqrtDelta, div_self hη]

/-- `(sqrtDelta k z)^2 = (deltaPoly k).eval z` everywhere on `ℂ` (for `k ≥ 1`). -/
public theorem sqrtDelta_sq {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    (sqrtDelta k z) ^ 2 = (deltaPoly k).eval z := by
  rw [sqrtDelta, mul_pow, cpow_half_sq, sqrtPsi_sq hk z, deltaPoly_eval_eq_one_sub_mul_psi hk z]

/-- `sqrtDelta k` is holomorphic on `deltaDomain (eta k) (radR k / eta k) φ` for any
`0 < φ < π / 2`. -/
public theorem differentiableOn_sqrtDelta {k : ℕ} (hk : 1 ≤ k) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ : φ < Real.pi / 2) :
    DifferentiableOn ℂ (sqrtDelta k) (deltaDomain (eta k : ℂ) (radR k / eta k) φ) := by
  have hη_pos := eta_pos hk
  have hsub : deltaDomain (eta k : ℂ) (radR k / eta k) φ ⊆ Metric.ball 0 (radR k) := by
    intro z hz
    rw [mem_ball_zero_iff]
    have hnorm := (mem_deltaDomain_iff.mp hz).1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos,
      div_mul_cancel₀ _ (ne_of_gt hη_pos)] at hnorm
    exact hnorm
  refine DifferentiableOn.mul ?_ ((differentiableOn_sqrtPsi hk).mono hsub)
  intro z hz
  have hslit := one_sub_div_mem_slitPlane_of_mem_deltaDomain hφ0 hφ hz
  have hsub_diff : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w / (eta k : ℂ)) z :=
    (differentiableAt_const 1).sub (differentiableAt_id.div_const (eta k : ℂ))
  exact (hsub_diff.cpow_const hslit).differentiableWithinAt

/-- `sqrtDelta k` is continuous on `closedBall 0 (eta k)`. -/
public theorem continuousOn_sqrtDelta_closedBall {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (sqrtDelta k) (Metric.closedBall 0 (eta k)) := by
  have hη_pos := eta_pos hk
  have hη_ne : (eta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hη_pos)
  have hsub : Metric.closedBall (0 : ℂ) (eta k) ⊆ Metric.ball 0 (radR k) :=
    Metric.closedBall_subset_ball (eta_mem_Ioo hk).2
  refine ContinuousOn.mul ?_ ((differentiableOn_sqrtPsi hk).continuousOn.mono hsub)
  intro z hz
  by_cases hze : z = (eta k : ℂ)
  · subst hze
    have h0 : ContinuousAt (fun u : ℂ ↦ u ^ (1 / 2 : ℂ)) (1 - (eta k : ℂ) / (eta k : ℂ)) := by
      rw [div_self hη_ne, sub_self]
      exact Complex.continuousAt_cpow_const_of_re_pos (Or.inl (le_refl 0)) (by norm_num)
    have hmap : ContinuousAt (fun w : ℂ ↦ 1 - w / (eta k : ℂ)) (eta k : ℂ) := by fun_prop
    exact (ContinuousAt.comp (g := fun u : ℂ ↦ u ^ (1 / 2 : ℂ))
      (f := fun w : ℂ ↦ 1 - w / (eta k : ℂ)) h0 hmap).continuousWithinAt
  · have hslit : 1 - z / (eta k : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      have hz_le : ‖z‖ ≤ eta k := mem_closedBall_zero_iff.mp hz
      have hdiv_le : ‖z / (eta k : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
        exact (div_le_one hη_pos).mpr hz_le
      have hre_nonneg : 0 ≤ (1 - z / (eta k : ℂ)).re := by
        simp only [sub_re, one_re]
        linarith [Complex.re_le_norm (z / (eta k : ℂ))]
      rcases eq_or_lt_of_le hre_nonneg with hre0 | hre_pos
      · right
        intro him0
        have h1 : (z / (eta k : ℂ)).re = 1 := by
          simp only [sub_re, one_re] at hre0; linarith
        have h2 : (z / (eta k : ℂ)).im = 0 := by
          simp only [sub_im, one_im, zero_sub, neg_eq_zero] at him0; exact him0
        have h3 : z / (eta k : ℂ) = 1 := Complex.ext h1 h2
        exact hze ((div_eq_one_iff_eq hη_ne).mp h3)
      · exact Or.inl hre_pos
    have hmap : ContinuousAt (fun w : ℂ ↦ 1 - w / (eta k : ℂ)) z := by fun_prop
    have hcont : ContinuousAt (fun w : ℂ ↦ (1 - w / (eta k : ℂ)) ^ (1 / 2 : ℂ)) z :=
      ContinuousAt.comp (g := fun u : ℂ ↦ u ^ (1 / 2 : ℂ))
        (f := fun w : ℂ ↦ 1 - w / (eta k : ℂ)) (continuousAt_cpow_const hslit) hmap
    exact hcont.continuousWithinAt

/-- `sqrtDelta k` is nonzero on `deltaDomain (eta k) (radR k / eta k) φ`. -/
public lemma sqrtDelta_ne_zero_of_mem_deltaDomain {k : ℕ} (hk : 1 ≤ k) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ : φ < Real.pi / 2) {z : ℂ}
    (hz : z ∈ deltaDomain (eta k : ℂ) (radR k / eta k) φ) :
    sqrtDelta k z ≠ 0 := by
  intro h0
  have hη_pos := eta_pos hk
  have hη_ne : (eta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hη_pos)
  have hz_norm : ‖z‖ < radR k := by
    have h := (mem_deltaDomain_iff.mp hz).1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos,
      div_mul_cancel₀ _ (ne_of_gt hη_pos)] at h
    exact h
  have hne : z ≠ (eta k : ℂ) := ((mem_deltaDomain_iff_arg hη_ne hφ0 hφ).mp hz).2.1
  have hd0 : (deltaPoly k).eval z = 0 := by
    rw [← sqrtDelta_sq hk z, h0, zero_pow two_ne_zero]
  exact deltaPoly_ne_zero_of_ne_eta hk (mem_closedBall_zero_iff.mpr (le_of_lt hz_norm)) hne hd0

/-- Explicit analytic square root `√p_k(z)` of `p_k(z) = (1 - z / ρ_k)(1 + (7+8k) ρ_k z)`. -/
public noncomputable def sqrtP (k : ℕ) (z : ℂ) : ℂ :=
  (1 - z / (rho k : ℂ)) ^ (1 / 2 : ℂ) * (1 + (7 + 8 * (k : ℂ)) * (rho k : ℂ) * z) ^ (1 / 2 : ℂ)

/-- `sqrtP k 0 = 1`. -/
public lemma sqrtP_zero (k : ℕ) : sqrtP k 0 = 1 := by
  simp [sqrtP]

/-- `(sqrtP k z)^2 = (pPoly k).eval z`. -/
public theorem sqrtP_sq (k : ℕ) (z : ℂ) : (sqrtP k z) ^ 2 = (pPoly k).eval z := by
  have hρ_ne : (rho k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (rho_pos k))
  have h1 : (1 - z / (rho k : ℂ)) * (1 + (7 + 8 * (k : ℂ)) * (rho k : ℂ) * z) =
      (pPoly k).eval z := by
    have hp0 := pPoly_eval_rho k
    rw [pPoly_eval] at hp0 ⊢
    field_simp [hρ_ne]
    linear_combination -z * hp0
  rw [sqrtP, mul_pow, cpow_half_sq, cpow_half_sq, h1]

/-- `sqrtP k` is holomorphic on `deltaDomain (rho k) (radR k / rho k) φ`. -/
public theorem differentiableOn_sqrtP {k : ℕ} {φ : ℝ}
    (hφ0 : 0 < φ) (hφ : φ < Real.pi / 2) :
    DifferentiableOn ℂ (sqrtP k) (deltaDomain (rho k : ℂ) (radR k / rho k) φ) := by
  have hρ_pos := rho_pos k
  intro z hz
  have hslit1 := one_sub_div_mem_slitPlane_of_mem_deltaDomain hφ0 hφ hz
  have hz_norm : ‖z‖ < radR k := by
    have h := (mem_deltaDomain_iff.mp hz).1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos,
      div_mul_cancel₀ _ (ne_of_gt hρ_pos)] at h
    exact h
  have hprod_lt : (7 + 8 * (k : ℝ)) * rho k * radR k < 1 := by
    have hR_pos := radR_pos k
    have h1 : (7 + 8 * (k : ℝ)) * rho k * radR k < (7 + 8 * (k : ℝ)) * (radR k) ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left (rho_lt_radR k) (by positivity)) hR_pos
    have h2 : (7 + 8 * (k : ℝ)) * (radR k) ^ 2 < 1 := by
      rw [radR_sq, ← div_eq_mul_inv, div_lt_one (by positivity)]
      linarith
    exact lt_trans h1 h2
  have hslit2 : 1 + (7 + 8 * (k : ℂ)) * (rho k : ℂ) * z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    have hnorm : ‖(7 + 8 * (k : ℂ)) * (rho k : ℂ) * z‖ < 1 := by
      rw [norm_mul, norm_mul,
        show (7 + 8 * (k : ℂ)) = ((7 + 8 * (k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity), abs_of_pos hρ_pos]
      calc (7 + 8 * (k : ℝ)) * rho k * ‖z‖
          < (7 + 8 * (k : ℝ)) * rho k * radR k := by gcongr
        _ < 1 := hprod_lt
    have hre_ge : -‖(7 + 8 * (k : ℂ)) * (rho k : ℂ) * z‖ ≤
        ((7 + 8 * (k : ℂ)) * (rho k : ℂ) * z).re := by
      linarith [Complex.abs_re_le_norm ((7 + 8 * (k : ℂ)) * (rho k : ℂ) * z),
        neg_abs_le ((7 + 8 * (k : ℂ)) * (rho k : ℂ) * z).re]
    simp only [add_re, one_re]
    linarith
  have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w / (rho k : ℂ)) z :=
    (differentiableAt_const 1).sub (differentiableAt_id.div_const (rho k : ℂ))
  have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + (7 + 8 * (k : ℂ)) * (rho k : ℂ) * w) z :=
    (differentiableAt_const 1).add ((differentiableAt_const _).mul differentiableAt_id)
  exact ((hd1.cpow_const hslit1).mul (hd2.cpow_const hslit2)).differentiableWithinAt

/-! ### Analytic Generating Functions `B_analytic` and `R_analytic` -/

/-- Analytic generating function `B_k(z) = (1 - z - √p_k(z)) / (4z)` (`main.tex:391`). -/
public noncomputable def B_analytic (k : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else (1 - z - sqrtP k z) / (4 * z)

/-- Analytic generating function `R_k(z) = (r_k(z) - √Δ_k(z)) / (4z)` (`eq:Rk`, `main.tex:497`). -/
public noncomputable def R_analytic (k : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else ((rPoly k).eval z - sqrtDelta k z) / (4 * z)

/-- Evaluation of `R_analytic k z` for `z ≠ 0`. -/
public lemma R_analytic_of_ne_zero (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    R_analytic k z = ((rPoly k).eval z - sqrtDelta k z) / (4 * z) := by
  simp only [R_analytic, hz, ↓reduceIte]

/-- Evaluation of `R_analytic k 0 = 0`. -/
public lemma R_analytic_zero (k : ℕ) : R_analytic k 0 = 0 := by
  simp [R_analytic]

/-- Exact value of `4 z R_k(z) = r_k(z) - √Δ_k(z)` for all `z : ℂ`. -/
public lemma four_mul_z_mul_R_analytic (k : ℕ) (z : ℂ) :
    4 * z * R_analytic k z = (rPoly k).eval z - sqrtDelta k z := by
  by_cases hz : z = 0
  · subst hz
    rw [R_analytic_zero, rPoly_eval, sqrtDelta_zero]
    rcases k with _ | k
    · simp
    · simp [zero_pow (show 2 * (k + 1) + 1 ≠ 0 by omega)]
  · rw [R_analytic_of_ne_zero k hz, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hz)]

private lemma B_analytic_eq_rationalized (k : ℕ) {z : ℂ} (hden : 1 - z + sqrtP k z ≠ 0) :
    B_analytic k z = 2 * ((k : ℂ) + 1) * z / (1 - z + sqrtP k z) := by
  by_cases hz : z = 0
  · subst hz; simp [B_analytic]
  · simp only [B_analytic, hz, ↓reduceIte]
    have h4z : 4 * z ≠ 0 := mul_ne_zero (by norm_num) hz
    rw [div_eq_div_iff h4z hden]
    have hsq := sqrtP_sq k z
    rw [pPoly_eval] at hsq
    linear_combination -hsq

private lemma R_analytic_eq_rationalized {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hden : (rPoly k).eval z + sqrtDelta k z ≠ 0) :
    R_analytic k z = 2 * z * (sPoly k).eval z / ((rPoly k).eval z + sqrtDelta k z) := by
  by_cases hz : z = 0
  · subst hz; simp [R_analytic]
  · rw [R_analytic_of_ne_zero k hz]
    have h4z : 4 * z ≠ 0 := mul_ne_zero (by norm_num) hz
    rw [div_eq_div_iff h4z hden]
    have hsq := sqrtDelta_sq hk z
    have hid := rPoly_sq_sub_eq_deltaPoly k z
    linear_combination -(hsq.trans hid.symm)

/-- `B_analytic k` is holomorphic on `deltaDomain (rho k) (radR k / rho k) φ`. -/
public theorem differentiableOn_B_analytic {k : ℕ} {φ : ℝ}
    (hφ0 : 0 < φ) (hφ : φ < Real.pi / 2) :
    DifferentiableOn ℂ (B_analytic k) (deltaDomain (rho k : ℂ) (radR k / rho k) φ) := by
  have hρ_pos := rho_pos k
  have hρ_ne : (rho k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ_pos)
  have hR_gt : 1 < radR k / rho k := (one_lt_div hρ_pos).mpr (rho_lt_radR k)
  have hopen := isOpen_deltaDomain (rho k : ℂ) (radR k / rho k) φ
  have hsqrtP := differentiableOn_sqrtP (k := k) hφ0 hφ
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hz0 : z = 0
  · subst hz0
    have h0_mem : (0 : ℂ) ∈ deltaDomain (rho k : ℂ) (radR k / rho k) φ :=
      ball_subset_deltaDomain hρ_ne hR_gt hφ0 hφ (by
        rw [mem_ball_zero_iff, norm_zero, norm_pos_iff]; exact hρ_ne)
    have hsqrt_at0 : DifferentiableAt ℂ (sqrtP k) 0 :=
      hsqrtP.differentiableAt (hopen.mem_nhds h0_mem)
    have hden_at0 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w + sqrtP k w) 0 :=
      ((differentiableAt_const 1).sub differentiableAt_id).add hsqrt_at0
    have hden0 : (1 : ℂ) - 0 + sqrtP k 0 ≠ 0 := by rw [sqrtP_zero]; norm_num
    have hrat_diff : DifferentiableAt ℂ
        (fun w : ℂ ↦ 2 * ((k : ℂ) + 1) * w / (1 - w + sqrtP k w)) 0 :=
      ((differentiableAt_const _).mul differentiableAt_id).div hden_at0 hden0
    refine hrat_diff.congr_of_eventuallyEq ?_
    filter_upwards [hden_at0.continuousAt.eventually_ne hden0] with w hw
    exact B_analytic_eq_rationalized k hw
  · have hsqrt_atz : DifferentiableAt ℂ (sqrtP k) z := hsqrtP.differentiableAt (hopen.mem_nhds hz)
    have hq_diff : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w - sqrtP k w) / (4 * w)) z :=
      (((differentiableAt_const 1).sub differentiableAt_id).sub hsqrt_atz).div
        ((differentiableAt_const 4).mul differentiableAt_id) (mul_ne_zero (by norm_num) hz0)
    refine hq_diff.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hz0] with w hw
    simp [B_analytic, hw]

/-- `R_analytic k` is holomorphic on `deltaDomain (eta k) (radR k / eta k) φ`. -/
public theorem differentiableOn_R_analytic {k : ℕ} (hk : 1 ≤ k) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ : φ < Real.pi / 2) :
    DifferentiableOn ℂ (R_analytic k) (deltaDomain (eta k : ℂ) (radR k / eta k) φ) := by
  have hη_pos := eta_pos hk
  have hη_ne : (eta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hη_pos)
  have hR_gt : 1 < radR k / eta k := (one_lt_div hη_pos).mpr (eta_mem_Ioo hk).2
  have hopen := isOpen_deltaDomain (eta k : ℂ) (radR k / eta k) φ
  have hsqrtD := differentiableOn_sqrtDelta hk hφ0 hφ
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hz0 : z = 0
  · subst hz0
    have h0_mem : (0 : ℂ) ∈ deltaDomain (eta k : ℂ) (radR k / eta k) φ :=
      ball_subset_deltaDomain hη_ne hR_gt hφ0 hφ (by
        rw [mem_ball_zero_iff, norm_zero, norm_pos_iff]; exact hη_ne)
    have hsqrt_at0 : DifferentiableAt ℂ (sqrtDelta k) 0 :=
      hsqrtD.differentiableAt (hopen.mem_nhds h0_mem)
    have hr_at0 : DifferentiableAt ℂ (fun w : ℂ ↦ (rPoly k).eval w) 0 := (rPoly k).differentiableAt
    have hs_at0 : DifferentiableAt ℂ (fun w : ℂ ↦ (sPoly k).eval w) 0 := (sPoly k).differentiableAt
    have hden_at0 : DifferentiableAt ℂ (fun w : ℂ ↦ (rPoly k).eval w + sqrtDelta k w) 0 :=
      hr_at0.add hsqrt_at0
    have hden0 : (rPoly k).eval 0 + sqrtDelta k 0 ≠ 0 := by
      rw [rPoly_eval, sqrtDelta_zero, zero_pow (show 2 * k + 1 ≠ 0 by omega)]; norm_num
    have hrat_diff : DifferentiableAt ℂ
        (fun w : ℂ ↦ 2 * w * (sPoly k).eval w / ((rPoly k).eval w + sqrtDelta k w)) 0 :=
      (((differentiableAt_const 2).mul differentiableAt_id).mul hs_at0).div hden_at0 hden0
    refine hrat_diff.congr_of_eventuallyEq ?_
    filter_upwards [hden_at0.continuousAt.eventually_ne hden0] with w hw
    exact R_analytic_eq_rationalized hk hw
  · have hsqrt_atz : DifferentiableAt ℂ (sqrtDelta k) z :=
      hsqrtD.differentiableAt (hopen.mem_nhds hz)
    have hq_diff : DifferentiableAt ℂ
        (fun w : ℂ ↦ ((rPoly k).eval w - sqrtDelta k w) / (4 * w)) z :=
      ((rPoly k).differentiableAt.sub hsqrt_atz).div
        ((differentiableAt_const 4).mul differentiableAt_id) (mul_ne_zero (by norm_num) hz0)
    refine hq_diff.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hz0] with w hw
    exact R_analytic_of_ne_zero k hw

/-- `R_analytic k` is continuous on `closedBall 0 (eta k)`. -/
public theorem continuousOn_R_analytic_closedBall {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (R_analytic k) (Metric.closedBall 0 (eta k)) := by
  have hη_pos := eta_pos hk
  have hη_ne : (eta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hη_pos)
  have hR_gt : 1 < radR k / eta k := (one_lt_div hη_pos).mpr (eta_mem_Ioo hk).2
  have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    have hdiff := (differentiableOn_R_analytic hk hφ0 hφ).differentiableAt
      ((isOpen_deltaDomain _ _ _).mem_nhds
        (ball_subset_deltaDomain hη_ne hR_gt hφ0 hφ (by
          rw [mem_ball_zero_iff, norm_zero, norm_pos_iff]; exact hη_ne)))
    exact hdiff.continuousAt.continuousWithinAt
  · have hcont_q : ContinuousWithinAt
        (fun w : ℂ ↦ ((rPoly k).eval w - sqrtDelta k w) / (4 * w))
        (Metric.closedBall 0 (eta k)) z :=
      (((rPoly k).continuous.continuousWithinAt).sub
        (continuousOn_sqrtDelta_closedBall hk z hz)).div
        (continuous_const.mul continuous_id).continuousWithinAt (mul_ne_zero (by norm_num) hz0)
    refine hcont_q.congr_of_eventuallyEq ?_ (R_analytic_of_ne_zero k hz0)
    filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hz0)] with w hw
    exact R_analytic_of_ne_zero k hw

/-- Exact Taylor coefficients of `B_analytic k`: `taylorCoeff (B_analytic k) n = bCount k n`. -/
public theorem taylorCoeff_B_analytic (k n : ℕ) :
    taylorCoeff (B_analytic k) n = (bCount k n : ℂ) := by
  set M : ℝ := (8 * k + 12 : ℝ)
  have hM : 0 < M := by positivity
  have hbound : ∀ m : ℕ, ‖(bCount k m : ℂ)‖ ≤ M ^ m := fun m ↦ by
    rw [Complex.norm_natCast]
    have h := bCount_le_pow k m
    have hcast : (bCount k m : ℝ) ≤ ((8 * k + 12 : ℕ) : ℝ) ^ m := by exact_mod_cast h
    simpa only [M, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
  set F : ℂ → ℂ := fun z ↦ ∑' m : ℕ, (bCount k m : ℂ) * z ^ m
  have hF_series := hasFPowerSeriesOnBall_tsum_of_bound hM hbound
  have hF_eq_quad : ∀ z : ℂ, ‖z‖ < (2 * M)⁻¹ →
      2 * z * (F z) ^ 2 - (1 - z) * F z + ((k : ℂ) + 1) * z = 0 := by
    intro z hz
    have hzM : ‖z‖ < M⁻¹ := lt_trans hz (by rw [inv_lt_inv₀ (by positivity) hM]; linarith)
    have hsum : Summable (fun m : ℕ ↦ (bCount k m : ℂ) * z ^ m) :=
      (summable_norm_mul_pow_of_bound hM hbound hzM).of_norm
    have hF_shift : F z = ((k : ℂ) + 1) * z +
        ∑' m : ℕ, (bCount k (m + 2) : ℂ) * z ^ (m + 2) := by
      dsimp only [F]
      rw [hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]
      simp only [bCount_zero, bCount_one, Nat.cast_zero, zero_mul, zero_add, Nat.cast_add,
        Nat.cast_one, pow_one]
    have hF_one : z * F z = ∑' m : ℕ, (bCount k (m + 1) : ℂ) * z ^ (m + 2) := by
      dsimp only [F]
      rw [hsum.tsum_eq_zero_add]
      simp only [bCount_zero, Nat.cast_zero, zero_mul, zero_add]
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_; ring
    have hzF2 : z * (F z) ^ 2 =
        ∑' m : ℕ, (∑ i ∈ Finset.range m, (bCount k (i + 1) : ℂ) * (bCount k (m - i) : ℂ)) *
          z ^ (m + 2) := by
      rw [sq]
      exact mul_tsum_mul_tsum_of_bound hM hbound hbound (by simp [bCount_zero])
        (by simp [bCount_zero]) hz
    have hsum1 : Summable (fun m : ℕ ↦ (bCount k (m + 1) : ℂ) * z ^ (m + 2)) :=
      (((summable_nat_add_iff 1).mpr hsum).mul_left z).congr fun m ↦ by ring
    have hsum2 : Summable (fun m : ℕ ↦
        (2 * ∑ i ∈ Finset.range m, (bCount k (i + 1) : ℂ) * (bCount k (m - i) : ℂ)) *
          z ^ (m + 2)) :=
      ((summable_cauchy_shift_of_bound hM hbound hbound hz).mul_left 2).congr fun m ↦ by ring
    have h2zF2 : 2 * z * (F z) ^ 2 =
        ∑' m : ℕ, (2 * ∑ i ∈ Finset.range m, (bCount k (i + 1) : ℂ) * (bCount k (m - i) : ℂ)) *
          z ^ (m + 2) := by
      rw [mul_assoc, hzF2, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_; ring
    have hcomb : F z = ((k : ℂ) + 1) * z + z * F z + 2 * z * (F z) ^ 2 := by
      calc F z = ((k : ℂ) + 1) * z + ∑' m : ℕ, (bCount k (m + 2) : ℂ) * z ^ (m + 2) := hF_shift
        _ = ((k : ℂ) + 1) * z +
              ((∑' m : ℕ, (bCount k (m + 1) : ℂ) * z ^ (m + 2)) +
                ∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
                  (bCount k (i + 1) : ℂ) * (bCount k (m - i) : ℂ)) * z ^ (m + 2)) := by
            rw [← hsum1.tsum_add hsum2]
            congr 1; refine tsum_congr fun m ↦ ?_
            have hrec : (bCount k (m + 2) : ℂ) = (bCount k (m + 1) : ℂ) +
                2 * ∑ i ∈ Finset.range m, (bCount k (i + 1) : ℂ) * (bCount k (m - i) : ℂ) := by
              exact_mod_cast bCount_succ_succ k m
            rw [hrec]; ring
        _ = ((k : ℂ) + 1) * z + z * F z + 2 * z * (F z) ^ 2 := by rw [← hF_one, ← h2zF2]; ring
    linear_combination -hcomb
  have heq_nhds : F =ᶠ[𝓝 (0 : ℂ)] B_analytic k := by
    have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
    have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
    have hρ_pos := rho_pos k
    have hρ_ne : (rho k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ_pos)
    have hR_gt : 1 < radR k / rho k := (one_lt_div hρ_pos).mpr (rho_lt_radR k)
    have hsqrt_cont : ContinuousAt (sqrtP k) 0 :=
      ((differentiableOn_sqrtP (k := k) hφ0 hφ).differentiableAt
        ((isOpen_deltaDomain _ _ _).mem_nhds
          (ball_subset_deltaDomain hρ_ne hR_gt hφ0 hφ (by
            rw [mem_ball_zero_iff, norm_zero, norm_pos_iff]; exact hρ_ne)))).continuousAt
    have hF_cont : ContinuousAt F 0 := hF_series.analyticAt.continuousAt
    have hsum_ne0 : ContinuousAt (fun z : ℂ ↦ (1 - z - 4 * z * F z) + sqrtP k z) 0 :=
      (((continuousAt_const.sub continuousAt_id).sub
        ((continuousAt_const.mul continuousAt_id).mul hF_cont)).add hsqrt_cont)
    have hval0 : (1 - (0 : ℂ) - 4 * 0 * F 0) + sqrtP k 0 = 2 := by rw [sqrtP_zero]; ring
    have hev_ne := hsum_ne0.eventually_ne (by rw [hval0]; norm_num : _ ≠ (0 : ℂ))
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr (by positivity : 0 < 2 * M)), hev_ne]
      with z hz hne
    by_cases hz0 : z = 0
    · subst hz0
      have hF0 : F 0 = 0 := by
        have h := hF_series.coeff_zero (fun _ ↦ 0)
        simp only [FormalMultilinearSeries.ofScalars_apply_eq, pow_zero, smul_eq_mul, mul_one,
          bCount_zero, Nat.cast_zero] at h
        exact h.symm
      simp [B_analytic, hF0]
    · have hquad := hF_eq_quad z (mem_ball_zero_iff.mp hz)
      have hsq : (1 - z - 4 * z * F z) ^ 2 = (sqrtP k z) ^ 2 := by
        rw [sqrtP_sq, pPoly_eval]
        linear_combination 8 * z * hquad
      have hdiff0 : (1 - z - 4 * z * F z) - sqrtP k z = 0 := by
        have hmul0 : ((1 - z - 4 * z * F z) - sqrtP k z) *
            ((1 - z - 4 * z * F z) + sqrtP k z) = 0 := by
          linear_combination hsq
        exact (mul_eq_zero.mp hmul0).resolve_right hne
      simp only [B_analytic, hz0, ↓reduceIte]
      have h4z : 4 * z ≠ 0 := mul_ne_zero (by norm_num) hz0
      exact eq_div_of_mul_eq h4z (by linear_combination -hdiff0)
  have hB_series : HasFPowerSeriesAt (B_analytic k)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (bCount k m : ℂ)) 0 :=
    hF_series.hasFPowerSeriesAt.congr heq_nhds
  exact taylorCoeff_eq_of_hasFPowerSeriesAt hB_series n

/-- Exact Taylor coefficients of `R_analytic k`: `taylorCoeff (R_analytic k) n = rCount k n`. -/
public theorem taylorCoeff_R_analytic {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    taylorCoeff (R_analytic k) n = (rCount k n : ℂ) := by
  set M : ℝ := (8 * k + 12 : ℝ)
  have hM : 0 < M := by positivity
  have hbound : ∀ m : ℕ, ‖(rCount k m : ℂ)‖ ≤ M ^ m := fun m ↦ by
    rw [Complex.norm_natCast]
    have h := le_trans (rCount_le_bCount k m) (bCount_le_pow k m)
    have hcast : (rCount k m : ℝ) ≤ ((8 * k + 12 : ℕ) : ℝ) ^ m := by exact_mod_cast h
    simpa only [M, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
  have hboundP : ∀ m : ℕ, ‖(rPCount k m : ℂ)‖ ≤ M ^ m := fun m ↦ by
    refine le_trans ?_ (hbound m)
    rw [Complex.norm_natCast, Complex.norm_natCast]
    have := rPCount_add_absorbing hk m
    exact_mod_cast (show rPCount k m ≤ rCount k m by omega)
  set F : ℂ → ℂ := fun z ↦ ∑' m : ℕ, (rCount k m : ℂ) * z ^ m
  have hF_series := hasFPowerSeriesOnBall_tsum_of_bound hM hbound
  have hF_eq_quad : ∀ z : ℂ, ‖z‖ < (2 * M)⁻¹ →
      2 * z * (F z) ^ 2 - (rPoly k).eval z * F z + z * (sPoly k).eval z = 0 := by
    intro z hz
    have hzM : ‖z‖ < M⁻¹ := lt_trans hz (by rw [inv_lt_inv₀ (by positivity) hM]; linarith)
    have hsum : Summable (fun m : ℕ ↦ (rCount k m : ℂ) * z ^ m) :=
      (summable_norm_mul_pow_of_bound hM hbound hzM).of_norm
    set FP : ℂ := F z - (C_k k : ℂ) * z ^ (2 * k)
    have hrP_eq : ∀ m : ℕ, (rPCount k m : ℂ) =
        (rCount k m : ℂ) - if m = 2 * k then (C_k k : ℂ) else 0 := by
      intro m
      have h := rPCount_add_absorbing hk m
      have hcast : (rPCount k m : ℂ) + (if m = 2 * k then (C_k k : ℂ) else 0) =
          (rCount k m : ℂ) := by
        split_ifs with hm
        · exact_mod_cast (by simpa [hm] using h)
        · exact_mod_cast (by simpa [hm] using h)
      linear_combination hcast
    have hFP_sum : FP = ∑' m : ℕ, (rPCount k m : ℂ) * z ^ m := by
      have hsing : Summable (fun m : ℕ ↦ (if m = 2 * k then (C_k k : ℂ) else 0) * z ^ m) := by
        refine summable_of_ne_finset_zero (s := {2 * k}) fun m hm ↦ ?_
        simp only [Finset.mem_singleton] at hm; simp [hm]
      have htsum_sing : ∑' m : ℕ, (if m = 2 * k then (C_k k : ℂ) else 0) * z ^ m =
          (C_k k : ℂ) * z ^ (2 * k) := by
        rw [tsum_eq_single (2 * k)]
        · simp
        · intro m hm; simp [hm]
      rw [show FP = F z - ∑' m : ℕ, (if m = 2 * k then (C_k k : ℂ) else 0) * z ^ m from by
          rw [htsum_sing], ← hsum.tsum_sub hsing]
      refine tsum_congr fun m ↦ ?_
      rw [hrP_eq m]; ring
    have hrP0 : rPCount k 0 = 0 := by
      have := rPCount_add_absorbing hk 0; rw [rCount_zero] at this; omega
    have hF_shift : F z = ((k : ℂ) + 1) * z +
        ∑' m : ℕ, (rCount k (m + 2) : ℂ) * z ^ (m + 2) := by
      dsimp only [F]
      rw [hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]
      simp only [rCount_zero, rCount_one, Nat.cast_zero, zero_mul, zero_add, Nat.cast_add,
        Nat.cast_one, pow_one]
    have hF_one : z * F z = ∑' m : ℕ, (rCount k (m + 1) : ℂ) * z ^ (m + 2) := by
      dsimp only [F]
      rw [hsum.tsum_eq_zero_add]
      simp only [rCount_zero, Nat.cast_zero, zero_mul, zero_add]
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_; ring
    have hzR2 : z * (F z) ^ 2 =
        ∑' m : ℕ, (∑ i ∈ Finset.range m, (rCount k (i + 1) : ℂ) * (rCount k (m - i) : ℂ)) *
          z ^ (m + 2) := by
      rw [sq]
      exact mul_tsum_mul_tsum_of_bound hM hbound hbound (by simp [rCount_zero])
        (by simp [rCount_zero]) hz
    have hzP2 : z * FP ^ 2 =
        ∑' m : ℕ, (∑ i ∈ Finset.range m, (rPCount k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) *
          z ^ (m + 2) := by
      rw [sq, hFP_sum]
      exact mul_tsum_mul_tsum_of_bound hM hboundP hboundP (by simp [hrP0]) (by simp [hrP0]) hz
    have hsum1 : Summable (fun m : ℕ ↦ (rCount k (m + 1) : ℂ) * z ^ (m + 2)) :=
      (((summable_nat_add_iff 1).mpr hsum).mul_left z).congr fun m ↦ by ring
    have hsumR2 := summable_cauchy_shift_of_bound hM hbound hbound hz
    have hsumP2 := summable_cauchy_shift_of_bound hM hboundP hboundP hz
    have hcomb : F z = ((k : ℂ) + 1) * z + z * F z + z * FP ^ 2 + z * (F z) ^ 2 := by
      calc F z = ((k : ℂ) + 1) * z + ∑' m : ℕ, (rCount k (m + 2) : ℂ) * z ^ (m + 2) := hF_shift
        _ = ((k : ℂ) + 1) * z +
              ((∑' m : ℕ, (rCount k (m + 1) : ℂ) * z ^ (m + 2)) +
                ((∑' m : ℕ, (∑ i ∈ Finset.range m,
                    (rPCount k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) * z ^ (m + 2)) +
                  ∑' m : ℕ, (∑ i ∈ Finset.range m,
                    (rCount k (i + 1) : ℂ) * (rCount k (m - i) : ℂ)) * z ^ (m + 2))) := by
            rw [← hsumP2.tsum_add hsumR2, ← hsum1.tsum_add (hsumP2.add hsumR2)]
            congr 1; refine tsum_congr fun m ↦ ?_
            have hrec : (rCount k (m + 2) : ℂ) = (rCount k (m + 1) : ℂ) +
                (∑ i ∈ Finset.range m, (rPCount k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) +
                (∑ i ∈ Finset.range m, (rCount k (i + 1) : ℂ) * (rCount k (m - i) : ℂ)) := by
              exact_mod_cast rCount_succ_succ k m
            rw [hrec]; ring
        _ = ((k : ℂ) + 1) * z + z * F z + z * FP ^ 2 + z * (F z) ^ 2 := by
            rw [← hF_one, ← hzP2, ← hzR2]; ring
    rw [rPoly_eval, sPoly_eval]
    have hpow2 : (z ^ (2 * k)) ^ 2 = z ^ (4 * k) := by rw [← pow_mul]; congr 1; omega
    have hpow1 : z * z ^ (2 * k) = z ^ (2 * k + 1) := by rw [pow_succ']
    simp only [FP] at hcomb
    linear_combination -hcomb - (C_k k : ℂ) ^ 2 * z * hpow2 + 2 * (C_k k : ℂ) * F z * hpow1
  have heq_nhds : F =ᶠ[𝓝 (0 : ℂ)] R_analytic k := by
    have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
    have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
    have hη_pos := eta_pos hk
    have hη_ne : (eta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hη_pos)
    have hR_gt : 1 < radR k / eta k := (one_lt_div hη_pos).mpr (eta_mem_Ioo hk).2
    have hsqrt_cont : ContinuousAt (sqrtDelta k) 0 :=
      ((differentiableOn_sqrtDelta hk hφ0 hφ).differentiableAt
        ((isOpen_deltaDomain _ _ _).mem_nhds
          (ball_subset_deltaDomain hη_ne hR_gt hφ0 hφ (by
            rw [mem_ball_zero_iff, norm_zero, norm_pos_iff]; exact hη_ne)))).continuousAt
    have hF_cont : ContinuousAt F 0 := hF_series.analyticAt.continuousAt
    have hsum_ne0 : ContinuousAt (fun z : ℂ ↦ ((rPoly k).eval z - 4 * z * F z) + sqrtDelta k z) 0 :=
      (((rPoly k).continuous.continuousAt.sub
        ((continuousAt_const.mul continuousAt_id).mul hF_cont)).add hsqrt_cont)
    have hval0 : ((rPoly k).eval 0 - 4 * 0 * F 0) + sqrtDelta k 0 = 2 := by
      rw [rPoly_eval, sqrtDelta_zero, zero_pow (show 2 * k + 1 ≠ 0 by omega)]; ring
    have hev_ne := hsum_ne0.eventually_ne (by rw [hval0]; norm_num : _ ≠ (0 : ℂ))
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr (by positivity : 0 < 2 * M)), hev_ne]
      with z hz hne
    by_cases hz0 : z = 0
    · subst hz0
      have hF0 : F 0 = 0 := by
        have h := hF_series.coeff_zero (fun _ ↦ 0)
        simp only [FormalMultilinearSeries.ofScalars_apply_eq, pow_zero, smul_eq_mul, mul_one,
          rCount_zero, Nat.cast_zero] at h
        exact h.symm
      simp [R_analytic, hF0]
    · have hquad := hF_eq_quad z (mem_ball_zero_iff.mp hz)
      have hsq : ((rPoly k).eval z - 4 * z * F z) ^ 2 = (sqrtDelta k z) ^ 2 := by
        rw [sqrtDelta_sq hk z, ← rPoly_sq_sub_eq_deltaPoly k z]
        linear_combination 8 * z * hquad
      have hdiff0 : ((rPoly k).eval z - 4 * z * F z) - sqrtDelta k z = 0 := by
        have hmul0 : (((rPoly k).eval z - 4 * z * F z) - sqrtDelta k z) *
            (((rPoly k).eval z - 4 * z * F z) + sqrtDelta k z) = 0 := by
          linear_combination hsq
        exact (mul_eq_zero.mp hmul0).resolve_right hne
      rw [R_analytic_of_ne_zero k hz0]
      have h4z : 4 * z ≠ 0 := mul_ne_zero (by norm_num) hz0
      exact eq_div_of_mul_eq h4z (by linear_combination -hdiff0)
  have hR_series : HasFPowerSeriesAt (R_analytic k)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (rCount k m : ℂ)) 0 :=
    hF_series.hasFPowerSeriesAt.congr heq_nhds
  exact taylorCoeff_eq_of_hasFPowerSeriesAt hR_series n

/-! ### Equation (2), Theorem 3 (`thm:asymt_Rk`), and Theorem 4 (`thm:asymt_ratio`) -/

/-- Helper converting a complex asymptotic equivalence on real-valued sequences to `ℝ`. -/
public lemma isEquivalent_real_of_complex {f g : ℕ → ℝ}
    (h : (fun n : ℕ ↦ (f n : ℂ)) ~[atTop] (fun n : ℕ ↦ (g n : ℂ))) :
    f ~[atTop] g := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff] at h ⊢
  intro c hc
  filter_upwards [h hc] with n hn
  simp only [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real] at hn ⊢
  exact hn

/-- Helper showing `(1 - z / ρ)^(1/2) ≠ 0` on `deltaDomain ρ R φ`. -/
private lemma cpow_half_one_sub_div_ne_zero {ρ : ℂ} (hρ : ρ ≠ 0) {R φ : ℝ}
    (hφ0 : 0 < φ) (hφ : φ < Real.pi / 2) {z : ℂ} (hz : z ∈ deltaDomain ρ R φ) :
    (1 - z / ρ) ^ (1 / 2 : ℂ) ≠ 0 := by
  have hz_ne : z ≠ ρ := ((mem_deltaDomain_iff_arg hρ hφ0 hφ).mp hz).2.1
  have h1z_ne : 1 - z / ρ ≠ 0 := by
    intro h0; exact hz_ne ((div_eq_one_iff_eq hρ).mp (sub_eq_zero.mp h0).symm)
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun ⟨h, _⟩ ↦ h1z_ne h

/-- **Equation (2) (`eq:znB(z)`, `main.tex:399`)**:
`[z^n] B_k(z) ~ √(2 - 2 ρ_k) / (8 ρ_k √π) * n^(-3/2) * ρ_k^(-n)`. -/
public theorem eq_znB {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ (bCount k n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (Real.sqrt (2 - 2 * rho k) / (8 * rho k * Real.sqrt Real.pi)) *
        (n : ℝ) ^ (-(3 / 2 : ℝ)) * (rho k ^ n)⁻¹) := by
  have hρ_pos := rho_pos k
  have hρ_ne : (rho k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ_pos)
  have hR_gt : 1 < radR k / rho k := (one_lt_div hρ_pos).mpr (rho_lt_radR k)
  have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  set D := deltaDomain (rho k : ℂ) (radR k / rho k) (Real.pi / 4)
  have h2ρ_eq : 1 + (7 + 8 * (k : ℝ)) * (rho k) ^ 2 = 2 - 2 * rho k := by
    have h : ((1 - 2 * rho k - (7 + 8 * (k : ℝ)) * (rho k) ^ 2 : ℝ) : ℂ) = 0 := by
      have hp := pPoly_eval_rho k
      rw [pPoly_eval] at hp
      push_cast
      exact hp
    have h0 : 1 - 2 * rho k - (7 + 8 * (k : ℝ)) * (rho k) ^ 2 = 0 := Complex.ofReal_eq_zero.mp h
    linarith
  have h2ρ_pos : 0 < 2 - 2 * rho k := by
    have : rho k < 1 / 4 := lt_of_lt_of_le (rho_lt_radR k) (radR_le_quarter hk)
    linarith
  set lam : ℂ := -(Real.sqrt (2 - 2 * rho k) : ℂ) / (4 * (rho k : ℂ))
  set c₀ : ℂ := (1 - (rho k : ℂ)) / (4 * (rho k : ℂ))
  have hlam_ne : lam ≠ 0 := div_ne_zero
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr h2ρ_pos))))
    (mul_ne_zero (by norm_num) hρ_ne)
  have hasymp : (fun z : ℂ ↦ (B_analytic k z - c₀) - lam * (1 - z / (rho k : ℂ)) ^ (1 / 2 : ℂ))
      =o[𝓝[D] (rho k : ℂ)] (fun z : ℂ ↦ (1 - z / (rho k : ℂ)) ^ (1 / 2 : ℂ)) := by
    set g₂ : ℂ → ℂ := fun z ↦ (1 + (7 + 8 * (k : ℂ)) * (rho k : ℂ) * z) ^ (1 / 2 : ℂ)
    have hg₂_at : ContinuousAt g₂ (rho k : ℂ) := by
      have hslit : 1 + (7 + 8 * (k : ℂ)) * (rho k : ℂ) * (rho k : ℂ) ∈ Complex.slitPlane := by
        rw [show 1 + (7 + 8 * (k : ℂ)) * (rho k : ℂ) * (rho k : ℂ) =
            ((2 - 2 * rho k : ℝ) : ℂ) by
          have : (1 : ℂ) + (7 + 8 * (k : ℂ)) * (rho k : ℂ) ^ 2 = ((2 - 2 * rho k : ℝ) : ℂ) := by
            exact_mod_cast h2ρ_eq
          linear_combination this]
        exact Complex.ofReal_mem_slitPlane.mpr h2ρ_pos
      have hmap : ContinuousAt
          (fun z : ℂ ↦ 1 + (7 + 8 * (k : ℂ)) * (rho k : ℂ) * z) (rho k : ℂ) := by fun_prop
      exact ContinuousAt.comp (g := fun u : ℂ ↦ u ^ (1 / 2 : ℂ))
        (continuousAt_cpow_const hslit) hmap
    have hg₂_val : g₂ (rho k : ℂ) = (Real.sqrt (2 - 2 * rho k) : ℂ) := by
      simp only [g₂]
      rw [show 1 + (7 + 8 * (k : ℂ)) * (rho k : ℂ) * (rho k : ℂ) =
          ((2 - 2 * rho k : ℝ) : ℂ) by
        have : (1 : ℂ) + (7 + 8 * (k : ℂ)) * (rho k : ℂ) ^ 2 = ((2 - 2 * rho k : ℝ) : ℂ) := by
          exact_mod_cast h2ρ_eq
        linear_combination this,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (le_of_lt h2ρ_pos), Real.sqrt_eq_rpow]
    have hq_tend : Tendsto (fun z : ℂ ↦
        ((1 - z) / (4 * z) - c₀) / (1 - z / (rho k : ℂ)) ^ (1 / 2 : ℂ) -
        (g₂ z / (4 * z) - (Real.sqrt (2 - 2 * rho k) : ℂ) / (4 * (rho k : ℂ))))
        (𝓝[D] (rho k : ℂ)) (𝓝 0) := by
      have hterm1 : Tendsto (fun z : ℂ ↦
          ((1 - z) / (4 * z) - c₀) / (1 - z / (rho k : ℂ)) ^ (1 / 2 : ℂ))
          (𝓝[D] (rho k : ℂ)) (𝓝 0) := by
        have hlim : Tendsto (fun z : ℂ ↦
            (1 - z / (rho k : ℂ)) ^ (1 / 2 : ℂ) / (4 * z)) (𝓝[D] (rho k : ℂ)) (𝓝 0) := by
          have h1 : Tendsto (fun z : ℂ ↦ (1 - z / (rho k : ℂ)) ^ (1 / 2 : ℂ))
              (𝓝[D] (rho k : ℂ)) (𝓝 0) := by
            have hc : ContinuousAt (fun u : ℂ ↦ u ^ (1 / 2 : ℂ)) 0 :=
              Complex.continuousAt_cpow_const_of_re_pos (Or.inl (le_refl 0)) (by norm_num)
            have hm : Tendsto (fun z : ℂ ↦ 1 - z / (rho k : ℂ)) (𝓝[D] (rho k : ℂ)) (𝓝 0) := by
              have hct : ContinuousAt (fun z : ℂ ↦ 1 - z / (rho k : ℂ)) (rho k : ℂ) := by fun_prop
              simpa [div_self hρ_ne] using hct.tendsto.mono_left nhdsWithin_le_nhds
            have hcomp := hc.tendsto.comp hm
            simpa only [Function.comp_def, Complex.zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0)]
              using hcomp
          have h2 : Tendsto (fun z : ℂ ↦ 4 * z) (𝓝[D] (rho k : ℂ)) (𝓝 (4 * (rho k : ℂ))) :=
            ((continuous_const (y := (4 : ℂ))).mul continuous_id).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          have hdiv : Tendsto (fun z : ℂ ↦ (1 - z / (rho k : ℂ)) ^ (1 / 2 : ℂ) / (4 * z))
              (𝓝[D] (rho k : ℂ)) (𝓝 (0 / (4 * (rho k : ℂ)))) :=
            h1.div h2 (mul_ne_zero (by norm_num) hρ_ne)
          simpa only [zero_div] using hdiv
        refine hlim.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hρ_ne), self_mem_nhdsWithin] with
          z hz hzm
        have hcpow_ne := cpow_half_one_sub_div_ne_zero hρ_ne hφ0 hφ hzm
        set w := (1 - z / (rho k : ℂ)) ^ (1 / 2 : ℂ)
        have hw2 : w ^ 2 = 1 - z / (rho k : ℂ) := cpow_half_sq _
        have hnum : (1 - z) / (4 * z) - c₀ = w ^ 2 / (4 * z) := by
          rw [hw2]; simp only [c₀]; field_simp [hz, hρ_ne]; ring
        rw [hnum]
        field_simp [hz, hcpow_ne]
      have hterm2 : Tendsto (fun z : ℂ ↦
          g₂ z / (4 * z) - (Real.sqrt (2 - 2 * rho k) : ℂ) / (4 * (rho k : ℂ)))
          (𝓝[D] (rho k : ℂ)) (𝓝 0) := by
        have h2 : Tendsto (fun z : ℂ ↦ 4 * z) (𝓝 (rho k : ℂ)) (𝓝 (4 * (rho k : ℂ))) :=
          ((continuous_const (y := (4 : ℂ))).mul continuous_id).continuousAt.tendsto
        have hdiv : Tendsto (fun z : ℂ ↦ g₂ z / (4 * z)) (𝓝[D] (rho k : ℂ))
            (𝓝 (g₂ (rho k : ℂ) / (4 * (rho k : ℂ)))) :=
          (hg₂_at.tendsto.div h2
            (mul_ne_zero (by norm_num) hρ_ne)).mono_left nhdsWithin_le_nhds
        rw [hg₂_val] at hdiv
        simpa using hdiv.sub_const ((Real.sqrt (2 - 2 * rho k) : ℂ) / (4 * (rho k : ℂ)))
      simpa using hterm1.sub hterm2
    rw [Asymptotics.isLittleO_iff_tendsto']
    · refine hq_tend.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hρ_ne), self_mem_nhdsWithin] with
        z hz hzm
      have hcpow_ne := cpow_half_one_sub_div_ne_zero hρ_ne hφ0 hφ hzm
      simp only [B_analytic, hz, ↓reduceIte, sqrtP, lam, g₂]
      set w := (1 - z / (rho k : ℂ)) ^ (1 / 2 : ℂ)
      field_simp [hz, hρ_ne, hcpow_ne]
      ring
    · filter_upwards [self_mem_nhdsWithin] with z hzm h0
      exact absurd h0 (cpow_half_one_sub_div_ne_zero hρ_ne hφ0 hφ hzm)
  have hν : ∀ m : ℕ, (1 / 2 : ℂ) ≠ (m : ℂ) := fun m hm ↦ by
    have hre := congr_arg Complex.re hm
    simp only [one_div, inv_re, re_ofNat, normSq_ofNat, Complex.natCast_re] at hre
    have : 2 * (m : ℝ) = 1 := by linarith
    have : 2 * m = 1 := by exact_mod_cast this
    omega
  have htr := thm_approxNewtonBinomial_add_const_isEquivalent hρ_ne hR_gt hφ0 hφ hν hlam_ne c₀
    (differentiableOn_B_analytic (k := k) hφ0 hφ) hasymp
  apply isEquivalent_real_of_complex
  refine (htr.congr_left
    (Filter.Eventually.of_forall fun n ↦ taylorCoeff_B_analytic k n)).congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [gamma_neg_one_half]
  have hpow : (n : ℂ) ^ (-(1 / 2 : ℂ) - 1) = (((n : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show -(1 / 2 : ℂ) - 1 = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_natCast, Complex.ofReal_cpow (le_of_lt hn_pos)]
  rw [hpow]
  simp only [lam]
  push_cast
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
  field_simp [hρ_ne, hpi]
  ring

/-- **Theorem 3 (`thm:asymt_Rk`, `main.tex:655-661`)**:
for every `k ≥ 1`,
`[z^n] R_k(z) ~ √(ψ_k(η_k)) / (8 η_k √π) * n^(-3/2) * η_k^(-n)`. -/
public theorem thm_asymt_Rk {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ (rCount k n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (Real.sqrt (psiReal k (eta k)) / (8 * eta k * Real.sqrt Real.pi)) *
        (n : ℝ) ^ (-(3 / 2 : ℝ)) * (eta k ^ n)⁻¹) := by
  have hη_pos := eta_pos hk
  have hη_ne : (eta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hη_pos)
  have hR_gt : 1 < radR k / eta k := (one_lt_div hη_pos).mpr (eta_mem_Ioo hk).2
  have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  set D := deltaDomain (eta k : ℂ) (radR k / eta k) (Real.pi / 4)
  have hψ_pos : 0 < psiReal k (eta k) := psiReal_pos_on_Icc hk ⟨le_of_lt hη_pos, le_refl _⟩
  set lam : ℂ := -(Real.sqrt (psiReal k (eta k)) : ℂ) / (4 * (eta k : ℂ))
  set c₀ : ℂ := (rPoly k).eval (eta k : ℂ) / (4 * (eta k : ℂ))
  have hlam_ne : lam ≠ 0 := div_ne_zero
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hψ_pos))))
    (mul_ne_zero (by norm_num) hη_ne)
  have hasymp : (fun z : ℂ ↦ (R_analytic k z - c₀) - lam * (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ))
      =o[𝓝[D] (eta k : ℂ)] (fun z : ℂ ↦ (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ)) := by
    have hη_ball : (eta k : ℂ) ∈ Metric.ball (0 : ℂ) (radR k) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
      exact (eta_mem_Ioo hk).2
    have hsqrtPsi_cont : ContinuousAt (sqrtPsi k) (eta k : ℂ) :=
      ((differentiableOn_sqrtPsi hk).differentiableAt
        (Metric.isOpen_ball.mem_nhds hη_ball)).continuousAt
    have hsqrtPsi_val : sqrtPsi k (eta k : ℂ) = (Real.sqrt (psiReal k (eta k)) : ℂ) :=
      sqrtPsi_ofReal_on_Icc hk ⟨le_of_lt hη_pos, le_refl _⟩
    have hsmooth_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (rPoly k).eval z / (4 * z)) (eta k : ℂ) :=
      (rPoly k).differentiableAt.div ((differentiableAt_const 4).mul differentiableAt_id)
        (mul_ne_zero (by norm_num) hη_ne)
    have hterm1 : (fun z : ℂ ↦ (rPoly k).eval z / (4 * z) - c₀) =o[𝓝[D] (eta k : ℂ)]
        (fun z : ℂ ↦ (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ)) := by
      have hO : (fun z : ℂ ↦ (rPoly k).eval z / (4 * z) - c₀) =O[𝓝 (eta k : ℂ)]
          (fun z : ℂ ↦ z - (eta k : ℂ)) := hsmooth_diff.hasFDerivAt.isBigO_sub
      have ho_lin : (fun z : ℂ ↦ z - (eta k : ℂ)) =o[𝓝[D] (eta k : ℂ)]
          (fun z : ℂ ↦ (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ)) := by
        rw [Asymptotics.isLittleO_iff_tendsto']
        · have hlim : Tendsto (fun z : ℂ ↦ -(eta k : ℂ) * (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ))
              (𝓝[D] (eta k : ℂ)) (𝓝 0) := by
            have hc : ContinuousAt (fun u : ℂ ↦ u ^ (1 / 2 : ℂ)) 0 :=
              Complex.continuousAt_cpow_const_of_re_pos (Or.inl (le_refl 0)) (by norm_num)
            have hm : Tendsto (fun z : ℂ ↦ 1 - z / (eta k : ℂ)) (𝓝[D] (eta k : ℂ)) (𝓝 0) := by
              have hct : ContinuousAt (fun z : ℂ ↦ 1 - z / (eta k : ℂ)) (eta k : ℂ) := by fun_prop
              simpa [div_self hη_ne] using hct.tendsto.mono_left nhdsWithin_le_nhds
            have hcomp := (hc.tendsto.comp hm).const_mul (-(eta k : ℂ))
            simpa only [Function.comp_def, Complex.zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0),
              mul_zero] using hcomp
          refine hlim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hzm
          have hcpow_ne := cpow_half_one_sub_div_ne_zero hη_ne hφ0 hφ hzm
          set w := (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ)
          have hw2 : w ^ 2 = 1 - z / (eta k : ℂ) := cpow_half_sq _
          have hnum : z - (eta k : ℂ) = -(eta k : ℂ) * w ^ 2 := by
            rw [hw2]; field_simp [hη_ne]; ring
          rw [hnum]
          field_simp [hcpow_ne]
        · filter_upwards [self_mem_nhdsWithin] with z hzm h0
          exact absurd h0 (cpow_half_one_sub_div_ne_zero hη_ne hφ0 hφ hzm)
      exact (hO.mono nhdsWithin_le_nhds).trans_isLittleO ho_lin
    have hterm2 : (fun z : ℂ ↦
        (-(sqrtPsi k z / (4 * z)) - lam) * (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ))
        =o[𝓝[D] (eta k : ℂ)] (fun z : ℂ ↦ (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ)) := by
      have htend : Tendsto (fun z : ℂ ↦ -(sqrtPsi k z / (4 * z)) - lam)
          (𝓝[D] (eta k : ℂ)) (𝓝 0) := by
        have h2 : Tendsto (fun z : ℂ ↦ 4 * z) (𝓝 (eta k : ℂ)) (𝓝 (4 * (eta k : ℂ))) :=
          ((continuous_const (y := (4 : ℂ))).mul continuous_id).continuousAt.tendsto
        have hdiv : Tendsto (fun z : ℂ ↦ -(sqrtPsi k z / (4 * z))) (𝓝[D] (eta k : ℂ))
            (𝓝 (-(sqrtPsi k (eta k : ℂ) / (4 * (eta k : ℂ))))) :=
          (hsqrtPsi_cont.tendsto.div h2
            (mul_ne_zero (by norm_num) hη_ne)).neg.mono_left nhdsWithin_le_nhds
        rw [hsqrtPsi_val] at hdiv
        simpa [lam, neg_div] using hdiv.sub_const lam
      rw [Asymptotics.isLittleO_iff_tendsto']
      · refine htend.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hzm
        exact (mul_div_cancel_right₀ _ (cpow_half_one_sub_div_ne_zero hη_ne hφ0 hφ hzm)).symm
      · filter_upwards [self_mem_nhdsWithin] with z hzm h0
        exact absurd h0 (cpow_half_one_sub_div_ne_zero hη_ne hφ0 hφ hzm)
    have hsum := hterm1.add hterm2
    refine hsum.congr' ?_ EventuallyEq.rfl
    filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hη_ne)] with z hz
    rw [R_analytic_of_ne_zero k hz, sqrtDelta]
    field_simp [hz]
    ring
  have hν : ∀ m : ℕ, (1 / 2 : ℂ) ≠ (m : ℂ) := fun m hm ↦ by
    have hre := congr_arg Complex.re hm
    simp only [one_div, inv_re, re_ofNat, normSq_ofNat, Complex.natCast_re] at hre
    have : 2 * (m : ℝ) = 1 := by linarith
    have : 2 * m = 1 := by exact_mod_cast this
    omega
  have htr := thm_approxNewtonBinomial_add_const_isEquivalent hη_ne hR_gt hφ0 hφ hν hlam_ne c₀
    (differentiableOn_R_analytic hk hφ0 hφ) hasymp
  apply isEquivalent_real_of_complex
  refine (htr.congr_left
    (Filter.Eventually.of_forall fun n ↦ taylorCoeff_R_analytic hk n)).congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [gamma_neg_one_half]
  have hpow : (n : ℂ) ^ (-(1 / 2 : ℂ) - 1) = (((n : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show -(1 / 2 : ℂ) - 1 = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_natCast, Complex.ofReal_cpow (le_of_lt hn_pos)]
  rw [hpow]
  simp only [lam]
  push_cast
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
  field_simp [hη_ne, hpi]
  ring

/-- **Theorem 4 (`thm:asymt_ratio`, `main.tex:663-673`)**:
for every `k ≥ 1`, the asymptotic ratio of expressions in `R` to standard expressions `RE` is
`(rCount k n) / (bCount k n) ~ √(ψ_k(η_k)) / √(2 - 2 ρ_k) * (ρ_k / η_k)^(n + 1)`. -/
public theorem thm_asymt_ratio {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ (rCount k n : ℝ) / (bCount k n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (Real.sqrt (psiReal k (eta k)) / Real.sqrt (2 - 2 * rho k)) *
        (rho k / eta k) ^ (n + 1)) := by
  have hdiv := (thm_asymt_Rk hk).div (eq_znB hk)
  refine hdiv.congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
  have hpi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hη : eta k ≠ 0 := ne_of_gt (eta_pos hk)
  have hρ : rho k ≠ 0 := ne_of_gt (rho_pos k)
  have h2ρ : Real.sqrt (2 - 2 * rho k) ≠ 0 := by
    have : rho k < 1 / 4 := lt_of_lt_of_le (rho_lt_radR k) (radR_le_quarter hk)
    exact ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  simp only [Pi.div_apply, pow_succ, div_pow]
  field_simp [hrpow, hpi, hη, hρ, h2ρ]

/-- Corollary of Theorem 4 (`main.tex:675-676`): for every `k ≥ 1`, the density
`rCount k n / bCount k n` tends to `0` as `n → ∞`. -/
public theorem thm_asymt_ratio_tendsto_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ (rCount k n : ℝ) / (bCount k n : ℝ)) atTop (𝓝 0) := by
  have hlt1 : rho k / eta k < 1 := (div_lt_one (eta_pos hk)).mpr (eta_mem_Ioo hk).1
  have h0 : 0 ≤ rho k / eta k := div_nonneg (le_of_lt (rho_pos k)) (le_of_lt (eta_pos hk))
  have hrhs : Tendsto
      (fun n : ℕ ↦ (Real.sqrt (psiReal k (eta k)) / Real.sqrt (2 - 2 * rho k)) *
        (rho k / eta k) ^ (n + 1)) atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt1).comp (tendsto_add_atTop_nat 1)
    simpa using hp.const_mul (Real.sqrt (psiReal k (eta k)) / Real.sqrt (2 - 2 * rho k))
  exact (thm_asymt_ratio hk).isBigO.trans_tendsto hrhs

end Papers.arxiv_2103_13175

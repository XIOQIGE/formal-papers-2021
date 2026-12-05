module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Gute, Xingjie Helen Li, "Maximum
   Principle Preserving Finite Difference Scheme for 1-D Nonlocal-to-Local Diffusion Problems",
   arXiv:2105.00601, https://arxiv.org/abs/2105.00601. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00601.KernelAndOperator

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Maximum Principle and Stability of the QNL Finite-Difference Scheme

Formalization of Section 4 (``) of Amanda Gute and Xingjie Helen Li,
*Maximum Principle Preserving Finite Difference Scheme for 1-D Nonlocal-to-Local Diffusion Problems*
(`arXiv:2105.00601`, 2021-05-02 snapshot):

- **Static Discrete Maximum Principle**: weak maximum principle
  (`max_{i ∈ I} v i ≤ max_{i ∈ I_B} v i` and equality) and strong interior-maximum constancy on
  `Icc 0 (2N)` (and on all of `I` when all second-moment weights `weight2` are strictly positive,
  e.g. when `γ > 0` on `(0, 1)`), established for both `discreteQNLOp` (`\eqref{QNL_FDM}`) and
  `discreteQNLOpSec4` (`\eqref{TMaxP_2}`).
- **Dynamic Discrete Maximum Principle**: under the CFL condition `Δt / Δx^2 ≤ 1 / 4` and
  nonpositive forcing `f ≤ 0`, any discrete solution satisfies the upper bound
  `u_i^n ≤ max { g_i | i ∈ I, q_i^m | i ∈ I_B, m ≤ N_T }`, for both `IsDiscreteQNLSolution`
  and `IsDiscreteQNLSolutionSec4`.
- **Inhomogeneous $\ell^\infty$ Stability Estimate**: using the comparison function
  `w_i^n = u_i^n + (T - n Δt) ‖f‖_{ℓ^∞}`, proves both the upper bound
  `u_i^n ≤ T ‖f‖_{ℓ^∞} + max { ‖g‖_{ℓ^∞(I)}, ‖q‖_{ℓ^∞(I_B)} }` and the two-sided stability bound
  `|u_i^n| ≤ T ‖f‖_{ℓ^∞} + max { ‖g‖_{ℓ^∞(I)}, ‖q‖_{ℓ^∞(I_B)} }`.

## Main declarations

- `Papers.arxiv_2105_00601.IsDiscreteQNLSolutionSec4`,
  `Papers.arxiv_2105_00601.isDiscreteQNLSolutionSec4_zero`.
- `Papers.arxiv_2105_00601.weight2_pos_of_posOn`,
  `Papers.arxiv_2105_00601.weight2_pos_constKernelProfile`,
  `Papers.arxiv_2105_00601.weight2_pos_linearKernelProfile`.
- `Papers.arxiv_2105_00601.discreteQNLOp_static_max_eq_of_interior`,
  `Papers.arxiv_2105_00601.discreteQNLOp_static_dmp`,
  `Papers.arxiv_2105_00601.discreteQNLOp_static_dmp_eq`,
  `Papers.arxiv_2105_00601.discreteQNLOp_static_const_of_interior_max`,
  `Papers.arxiv_2105_00601.discreteQNLOpSec4_static_dmp`,
  `Papers.arxiv_2105_00601.discreteQNLOpSec4_static_const_of_interior_max`.
- `Papers.arxiv_2105_00601.discreteQNLOp_dynamic_dmp`,
  `Papers.arxiv_2105_00601.discreteQNLOp_dynamic_dmp_sup`,
  `Papers.arxiv_2105_00601.discreteQNLOpSec4_dynamic_dmp`,
  `Papers.arxiv_2105_00601.discreteQNLOpSec4_dynamic_dmp_sup`.
- `Papers.arxiv_2105_00601.discreteQNLOp_stability_upper`,
  `Papers.arxiv_2105_00601.discreteQNLOp_stability_abs`,
  `Papers.arxiv_2105_00601.discreteQNLOpSec4_stability_upper`,
  `Papers.arxiv_2105_00601.discreteQNLOpSec4_stability_abs`.

## Source correspondence

- Section 4 (``, `\eqref{MaxP}`, `\eqref{TMaxP_2}`, lines 478–539):
  `discreteQNLOp_static_dmp`, `discreteQNLOp_static_dmp_eq`,
  `discreteQNLOp_static_const_of_interior_max`, `discreteQNLOpSec4_static_dmp`,
  `discreteQNLOpSec4_static_const_of_interior_max`.
- Section 4 (``, `\eqref{discLtNDiffEq}`, `\eqref{DMP_dynamic_eq}`,
  `\eqref{DMP_2}`–`\eqref{DMP_7}`, lines 545–670): `IsDiscreteQNLSolutionSec4`,
  `discreteQNLOp_dynamic_dmp`, `discreteQNLOp_dynamic_dmp_sup`,
  `discreteQNLOpSec4_dynamic_dmp`, `discreteQNLOpSec4_dynamic_dmp_sup`.
- Section 4 Corollary (`\eqref{DMP_10}`, lines 672–706):
  `discreteQNLOp_stability_upper`, `discreteQNLOp_stability_abs`,
  `discreteQNLOpSec4_stability_upper`, `discreteQNLOpSec4_stability_abs`.

## Formalization Notes

- In Theorem `thm_DMP_static`, the weak maximum principle `max_{i ∈ I} v i ≤ max_{i ∈ I_B} v i`
  (with equality since `I_B ⊆ I`) holds without extra assumptions, whereas the literal claim that
  equality forces `v` to be constant on `I` fails for non-constant discrete subharmonic functions;
  moreover, an interior maximizer forces constancy on `Icc 0 (2N)` unconditionally and on all of
  `I` when `0 < weight2 N γ_δ k` for all `1 ≤ k ≤ r`.
-/

@[expose] public section

namespace Papers.arxiv_2105_00601

open MeasureTheory Set
open scoped Interval

/-! ### 1. Section 4 Evolution Predicate and Kernel Positivity Helpers -/

section Setup

/-- Full space-time discrete QNL evolution scheme using the second-moment transitional operator
`discreteQNLOpSec4`. -/
structure IsDiscreteQNLSolutionSec4 (N r N_T : ℕ) (T : ℝ) (γ_δ : ℝ → ℝ)
    (u : ℤ → ℕ → ℝ) (f : ℤ → ℕ → ℝ) (g : ℤ → ℝ) (q : ℤ → ℕ → ℝ) : Prop where
  /-- Explicit Euler time-stepping equation on interior nodes `i ∈ I_Ω` for `0 ≤ n < N_T`. -/
  step : ∀ i ∈ interiorIdx N, ∀ n < N_T,
    (u i (n + 1) - u i n) / Δt T N_T = discreteQNLOpSec4 N r γ_δ (fun k ↦ u k n) i + f i n
  /-- Initial condition at `n = 0` on the total computational stencil `I`. -/
  ic : ∀ i ∈ totalIdx N r, u i 0 = g i
  /-- Boundary condition on `I_B` for all time levels `n : ℕ`. -/
  bc : ∀ i ∈ bdryIdx N r, ∀ n, u i n = q i n

/-- Explicit time-step update equation for `IsDiscreteQNLSolutionSec4` when `0 < T` and
`1 ≤ N_T`. -/
theorem IsDiscreteQNLSolutionSec4.step_eq {N r N_T : ℕ} {T : ℝ} {γ_δ : ℝ → ℝ}
    {u : ℤ → ℕ → ℝ} {f : ℤ → ℕ → ℝ} {g : ℤ → ℝ} {q : ℤ → ℕ → ℝ}
    (hu : IsDiscreteQNLSolutionSec4 N r N_T T γ_δ u f g q) (hT : 0 < T) (hNT : 1 ≤ N_T)
    {i : ℤ} (hi : i ∈ interiorIdx N) {n : ℕ} (hn : n < N_T) :
    u i (n + 1) = u i n + Δt T N_T * (discreteQNLOpSec4 N r γ_δ (fun k ↦ u k n) i + f i n) := by
  have hdt : Δt T N_T ≠ 0 := Δt_ne_zero hT hNT
  have hstep := hu.step i hi n hn
  field_simp [hdt] at hstep
  linarith

/-- The identically zero grid function satisfies `IsDiscreteQNLSolutionSec4` for zero data. -/
theorem isDiscreteQNLSolutionSec4_zero (N r N_T : ℕ) (T : ℝ) (γ_δ : ℝ → ℝ) :
    IsDiscreteQNLSolutionSec4 N r N_T T γ_δ (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
      (fun _ _ ↦ 0) where
  step _ _ _ _ := by simp
  ic _ _ := rfl
  bc _ _ _ := rfl

private lemma isDiscreteQNLSolution_neg {N r N_T : ℕ} {T : ℝ} {γ_δ : ℝ → ℝ}
    {u f : ℤ → ℕ → ℝ} {g : ℤ → ℝ} {q : ℤ → ℕ → ℝ}
    (hu : IsDiscreteQNLSolution N r N_T T γ_δ u f g q) :
    IsDiscreteQNLSolution N r N_T T γ_δ (-u) (-f) (-g) (-q) where
  step i hi n hn := by
    have hneg : (fun k ↦ (-u) k n) = (-1 : ℝ) • (fun k ↦ u k n) := by
      ext k; simp [Pi.neg_apply]
    have hs := hu.step i hi n hn
    rw [hneg, discreteQNLOp_smul]
    calc
      ((-u) i (n + 1) - (-u) i n) / Δt T N_T
        = -((u i (n + 1) - u i n) / Δt T N_T) := by
          change (-(u i (n + 1)) - -(u i n)) / Δt T N_T = _; ring
      _ = -(discreteQNLOp N r γ_δ (fun k ↦ u k n) i + f i n) := by rw [hs]
      _ = (-1 : ℝ) * discreteQNLOp N r γ_δ (fun k ↦ u k n) i + (-f) i n := by
          change _ = -1 * _ + -(f i n); ring
  ic i hi := by simp [hu.ic i hi]
  bc i hi n := by simp [hu.bc i hi n]

private lemma isDiscreteQNLSolutionSec4_neg {N r N_T : ℕ} {T : ℝ} {γ_δ : ℝ → ℝ}
    {u f : ℤ → ℕ → ℝ} {g : ℤ → ℝ} {q : ℤ → ℕ → ℝ}
    (hu : IsDiscreteQNLSolutionSec4 N r N_T T γ_δ u f g q) :
    IsDiscreteQNLSolutionSec4 N r N_T T γ_δ (-u) (-f) (-g) (-q) where
  step i hi n hn := by
    have hneg : (fun k ↦ (-u) k n) = (-1 : ℝ) • (fun k ↦ u k n) := by
      ext k; simp [Pi.neg_apply]
    have hs := hu.step i hi n hn
    rw [hneg, discreteQNLOpSec4_smul]
    calc
      ((-u) i (n + 1) - (-u) i n) / Δt T N_T
        = -((u i (n + 1) - u i n) / Δt T N_T) := by
          change (-(u i (n + 1)) - -(u i n)) / Δt T N_T = _; ring
      _ = -(discreteQNLOpSec4 N r γ_δ (fun k ↦ u k n) i + f i n) := by rw [hs]
      _ = (-1 : ℝ) * discreteQNLOpSec4 N r γ_δ (fun k ↦ u k n) i + (-f) i n := by
          change _ = -1 * _ + -(f i n); ring
  ic i hi := by simp [hu.ic i hi]
  bc i hi n := by simp [hu.bc i hi n]

/-- Strict positivity of every subinterval weight `weight2 N (rescaledKernel (horizon N r) γ) k`
(`1 ≤ k ≤ r`) when `γ` is strictly positive on `(0, 1)`. -/
theorem weight2_pos_of_posOn {γ : ℝ → ℝ} (hγ : IsQNLProfile γ)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < γ s) {N r k : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    0 < weight2 N (rescaledKernel (horizon N r) γ) k := by
  have hδ : 0 < horizon N r := horizon_pos hN hr
  have hdx : 0 < Δx N := Δx_pos hN
  let a : ℝ := ((k - 1 : ℕ) : ℝ) * Δx N
  let b : ℝ := (k : ℝ) * Δx N
  have hab : a < b := by
    dsimp only [a, b]
    have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast Nat.sub_lt hk1 zero_lt_one
    exact mul_lt_mul_of_pos_right hlt hdx
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hdx.le
  have hbδ : b ≤ horizon N r := by
    dsimp only [b]; rw [horizon_def]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkr) hdx.le
  have hint := intervalIntegrable_sq_mul_rescaledKernel hγ hδ ha0 hab.le hbδ
  rw [weight2_def]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hint (fun s hs ↦ ?_) hab
  have hs0 : 0 < s := lt_of_le_of_lt ha0 hs.1
  have hsδ : s < horizon N r := lt_of_lt_of_le hs.2 hbδ
  have hdiv : s / horizon N r ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hs0 hδ, (div_lt_one hδ).mpr hsδ⟩
  have hker : 0 < rescaledKernel (horizon N r) γ s := by
    rw [rescaledKernel_apply, abs_of_pos hs0]
    exact mul_pos (pow_pos (inv_pos.mpr hδ) 3) (hpos _ hdiv)
  exact mul_pos (sq_pos_of_pos hs0) hker

/-- Strict positivity of `weight2` for `constKernelProfile`. -/
theorem weight2_pos_constKernelProfile {N r k : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    0 < weight2 N (rescaledKernel (horizon N r) constKernelProfile) k :=
  weight2_pos_of_posOn isQNLProfile_constKernelProfile
    (fun s hs ↦ by simp [constKernelProfile_apply, Ioo_subset_Icc_self hs]) hN hr hk1 hkr

/-- Strict positivity of `weight2` for `linearKernelProfile`. -/
theorem weight2_pos_linearKernelProfile {N r k : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    0 < weight2 N (rescaledKernel (horizon N r) linearKernelProfile) k :=
  weight2_pos_of_posOn isQNLProfile_linearKernelProfile
    (fun s hs ↦ by
      simp only [linearKernelProfile_apply, Ioo_subset_Icc_self hs, ↓reduceIte]; linarith [hs.2])
    hN hr hk1 hkr

private lemma integral_gridPt_horizon_mul_nonneg {γ : ℝ → ℝ} (hγ : IsQNLProfile γ)
    {N r : ℕ} {i : ℤ} (hiN : (N : ℤ) ≤ i) (hir : i ≤ (N : ℤ) + r) :
    0 ≤ ∫ s in (gridPt N i)..(horizon N r), s * rescaledKernel (horizon N r) γ s := by
  refine intervalIntegral.integral_nonneg (gridPt_le_horizon_of_le hir) fun s hs ↦ ?_
  exact mul_nonneg ((gridPt_nonneg_of_le hiN).trans hs.1)
    (rescaledKernel_nonneg hγ (horizon_nonneg N r) s)

private lemma integral_zero_gridPt_sq_pos {γ : ℝ → ℝ} (hγ : IsQNLProfile γ)
    {N r : ℕ} (hN : 1 ≤ N) {i : ℤ} (hi_gt : (N : ℤ) < i)
    (hir : i ≤ (N : ℤ) + r) :
    0 < ∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * rescaledKernel (horizon N r) γ s := by
  have hpos : 0 < gridPt N i := by
    rw [gridPt_apply]
    exact mul_pos (by exact_mod_cast sub_pos.mpr hi_gt) (Δx_pos hN)
  exact integral_zero_pos_sq_mul_rescaledKernel hγ hpos (gridPt_le_horizon_of_le hir)

private lemma integral_zero_gridPt_sq_nonneg {γ : ℝ → ℝ} (hγ : IsQNLProfile γ)
    {N r : ℕ} {i : ℤ} (hiN : (N : ℤ) ≤ i) :
    0 ≤ ∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * rescaledKernel (horizon N r) γ s := by
  refine intervalIntegral.integral_nonneg (gridPt_nonneg_of_le hiN) fun s _ ↦ ?_
  exact mul_nonneg (sq_nonneg s) (rescaledKernel_nonneg hγ (horizon_nonneg N r) s)

private lemma sum_Icc_le_sum_Icc_weight2 {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {N r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) :
    ∑ j ∈ Finset.Icc 1 r, (weight2 N (rescaledKernel (horizon N r) γ) j / (j : ℝ) ^ 2) ≤ 1 := by
  calc
    ∑ j ∈ Finset.Icc 1 r, (weight2 N (rescaledKernel (horizon N r) γ) j / (j : ℝ) ^ 2)
      ≤ ∑ j ∈ Finset.Icc 1 r, weight2 N (rescaledKernel (horizon N r) γ) j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have hsq : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
        have hw := weight2_nonneg (fun s ↦ rescaledKernel_nonneg hγ (horizon_nonneg N r) s) N j
        exact div_le_self hw hsq
    _ = 1 := sum_weight2_eq_one hγ hN hr

end Setup

/-! ### 2. Static Discrete Maximum Principle (``) -/

section StaticDMP

private lemma nonlocal_neighbor_eq_max {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {v : ℤ → ℝ} {M : ℝ}
    (hv_le : ∀ k ∈ totalIdx N r, v k ≤ M)
    {j : ℤ} (hj : j ∈ interiorIdx N) (hjN : j ≤ N) (hjM : v j = M)
    (hsub : 0 ≤ discreteQNLOp N r (rescaledKernel (horizon N r) γ) v j) :
    v (j + 1) = M ∧ v (j - 1) = M ∧
      (∀ k ∈ Finset.Icc 1 r, 0 < weight2 N (rescaledKernel (horizon N r) γ) k →
        v (j + (k : ℤ)) = M ∧ v (j - (k : ℤ)) = M) := by
  have hN : 1 ≤ N := hr.trans hrN
  let γ_δ := rescaledKernel (horizon N r) γ
  rw [discreteQNLOp_of_le N r γ_δ v hjN] at hsub
  have hterm_nonpos : ∀ k ∈ Finset.Icc 1 r,
      (v (j + (k : ℤ)) - 2 * v j + v (j - (k : ℤ))) / ((k : ℝ) * Δx N) ^ 2 *
        weight2 N γ_δ k ≤ 0 := by
    intro k hk
    have hp := hv_le (j + k) (add_mem_totalIdx_of_nonlocal hrN hj hjN hk)
    have hm := hv_le (j - k) (sub_mem_totalIdx_of_nonlocal hj hk)
    have hnum : v (j + (k : ℤ)) - 2 * v j + v (j - (k : ℤ)) ≤ 0 := by linarith
    have hw : 0 ≤ weight2 N γ_δ k :=
      weight2_nonneg (fun s ↦ rescaledKernel_nonneg hγ (horizon_nonneg N r) s) N k
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)) hw
  have hsum_zero : ∑ k ∈ Finset.Icc 1 r,
      (v (j + (k : ℤ)) - 2 * v j + v (j - (k : ℤ))) / ((k : ℝ) * Δx N) ^ 2 *
        weight2 N γ_δ k = 0 :=
    le_antisymm (Finset.sum_nonpos hterm_nonpos) hsub
  have heach_zero : ∀ k ∈ Finset.Icc 1 r,
      (v (j + (k : ℤ)) - 2 * v j + v (j - (k : ℤ))) / ((k : ℝ) * Δx N) ^ 2 *
        weight2 N γ_δ k = 0 := by
    intro k hk
    exact le_antisymm (hterm_nonpos k hk) (by
      by_contra hlt
      have hneg : (v (j + (k : ℤ)) - 2 * v j + v (j - (k : ℤ))) / ((k : ℝ) * Δx N) ^ 2 *
          weight2 N γ_δ k < 0 := lt_of_not_ge hlt
      have hrest : ∑ m ∈ (Finset.Icc 1 r).erase k,
          (v (j + (m : ℤ)) - 2 * v j + v (j - (m : ℤ))) / ((m : ℝ) * Δx N) ^ 2 *
            weight2 N γ_δ m ≤ 0 :=
        Finset.sum_nonpos fun m hm ↦ hterm_nonpos m (Finset.mem_of_mem_erase hm)
      have hdecomp := Finset.add_sum_erase (Finset.Icc 1 r)
        (fun m ↦ (v (j + (m : ℤ)) - 2 * v j + v (j - (m : ℤ))) / ((m : ℝ) * Δx N) ^ 2 *
          weight2 N γ_δ m) hk
      linarith)
  have hwt_imp : ∀ k ∈ Finset.Icc 1 r, 0 < weight2 N γ_δ k →
      v (j + (k : ℤ)) = M ∧ v (j - (k : ℤ)) = M := by
    intro k hk hw_pos
    have hzk := heach_zero k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden_pos : 0 < ((k : ℝ) * Δx N) ^ 2 := sq_pos_of_pos (mul_pos hk_pos (Δx_pos hN))
    have hdiv0 : (v (j + (k : ℤ)) - 2 * v j + v (j - (k : ℤ))) / ((k : ℝ) * Δx N) ^ 2 = 0 :=
      (mul_eq_zero.mp hzk).resolve_right hw_pos.ne'
    have hnum0 : v (j + (k : ℤ)) - 2 * v j + v (j - (k : ℤ)) = 0 :=
      (div_eq_zero_iff.mp hdiv0).resolve_right hden_pos.ne'
    have hp := hv_le (j + k) (add_mem_totalIdx_of_nonlocal hrN hj hjN hk)
    have hm := hv_le (j - k) (sub_mem_totalIdx_of_nonlocal hj hk)
    exact ⟨by linarith, by linarith⟩
  have h1 := hwt_imp 1 (Finset.left_mem_Icc.mpr hr) (weight2_pos_one hγ hN hr)
  refine ⟨?_, ?_, hwt_imp⟩
  · simpa using h1.1
  · simpa using h1.2

private lemma discreteQNLOp_interior_neighbor_eq_max {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {v : ℤ → ℝ} {M : ℝ}
    (hv_le : ∀ k ∈ totalIdx N r, v k ≤ M)
    {j : ℤ} (hj : j ∈ interiorIdx N) (hjM : v j = M)
    (hsub : 0 ≤ discreteQNLOp N r (rescaledKernel (horizon N r) γ) v j) :
    v (j + 1) = M ∧ v (j - 1) = M := by
  have hN : 1 ≤ N := hr.trans hrN
  let γ_δ := rescaledKernel (horizon N r) γ
  by_cases hjN : j ≤ N
  · exact ⟨(nonlocal_neighbor_eq_max hr hrN hγ hv_le hj hjN hjM hsub).1,
      (nonlocal_neighbor_eq_max hr hrN hγ hv_le hj hjN hjM hsub).2.1⟩
  · have hj_gt : (N : ℤ) < j := not_le.mp hjN
    by_cases hjr : j ≤ (N : ℤ) + r
    · rw [discreteQNLOp_transitional_eq_simplified N r γ_δ v hj_gt hjr] at hsub
      have hterm1 : ∑ k ∈ Finset.Icc ((j - N).toNat + 1) r,
          (v (j - (k : ℤ) + 1) - v j) / (((k : ℝ) - 1) * Δx N) * weight1 N γ_δ k ≤ 0 := by
        refine Finset.sum_nonpos fun k hk ↦ ?_
        have hk2 : 2 ≤ k := by simp only [Finset.mem_Icc] at hk; omega
        have hden : 0 ≤ ((k : ℝ) - 1) * Δx N := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          exact mul_nonneg (by linarith) (Δx_nonneg N)
        have hm := hv_le (j - k + 1) (sub_add_one_mem_totalIdx_of_transitional hrN hj hj_gt hk)
        have hnum : v (j - (k : ℤ) + 1) - v j ≤ 0 := by linarith
        exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum hden)
          (weight1_nonneg (fun s ↦ rescaledKernel_nonneg hγ (horizon_nonneg N r) s) N k)
      have hp1 := hv_le (j + 1) (add_one_mem_totalIdx_of_interior hr hj)
      have hm1 := hv_le (j - 1) (sub_one_mem_totalIdx_of_interior hr hj)
      have hint1 : 0 ≤ ∫ s in (gridPt N j)..(horizon N r), s * γ_δ s :=
        integral_gridPt_horizon_mul_nonneg hγ hj_gt.le hjr
      have hterm2 : (∫ s in (gridPt N j)..(horizon N r), s * γ_δ s) *
          ((v (j + 1) - v j) / Δx N) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hint1
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (Δx_nonneg N))
      have hc3 : 0 < (∫ s in (0 : ℝ)..(gridPt N j), s ^ 2 * γ_δ s) +
          gridPt N j * ∫ s in (gridPt N j)..(horizon N r), s * γ_δ s :=
        add_pos_of_pos_of_nonneg (integral_zero_gridPt_sq_pos hγ hN hj_gt hjr)
          (mul_nonneg (gridPt_nonneg_of_le hj_gt.le) hint1)
      have hterm3 : 0 ≤ ((∫ s in (0 : ℝ)..(gridPt N j), s ^ 2 * γ_δ s) +
            gridPt N j * ∫ s in (gridPt N j)..(horizon N r), s * γ_δ s) *
          ((v (j + 1) - 2 * v j + v (j - 1)) / (Δx N) ^ 2) := by linarith
      have hdiv_nonneg : 0 ≤ (v (j + 1) - 2 * v j + v (j - 1)) / (Δx N) ^ 2 :=
        nonneg_of_mul_nonneg_right hterm3 hc3
      have hdx2 : 0 < (Δx N) ^ 2 := sq_pos_of_pos (Δx_pos hN)
      have hnum_nonneg : 0 ≤ v (j + 1) - 2 * v j + v (j - 1) := by
        have hm := mul_nonneg hdiv_nonneg hdx2.le
        rwa [div_mul_cancel₀ _ hdx2.ne'] at hm
      exact ⟨by linarith, by linarith⟩
    · have hjr_gt : (N : ℤ) + r < j := not_le.mp hjr
      rw [discreteQNLOp_of_gt N r γ_δ v hjr_gt] at hsub
      have hp1 := hv_le (j + 1) (add_one_mem_totalIdx_of_interior hr hj)
      have hm1 := hv_le (j - 1) (sub_one_mem_totalIdx_of_interior hr hj)
      have hdx2 : 0 < (Δx N) ^ 2 := sq_pos_of_pos (Δx_pos hN)
      have hnum_nonneg : 0 ≤ v (j + 1) - 2 * v j + v (j - 1) := by
        have hm := mul_nonneg hsub hdx2.le
        rwa [div_mul_cancel₀ _ hdx2.ne'] at hm
      exact ⟨by linarith, by linarith⟩

private lemma propagate_max_on_Icc {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N)
    {v : ℤ → ℝ} {M : ℝ}
    (hstep : ∀ j ∈ interiorIdx N, v j = M → v (j + 1) = M ∧ v (j - 1) = M)
    {j₀ : ℤ} (hj₀ : j₀ ∈ interiorIdx N) (hj₀M : v j₀ = M) :
    ∀ k ∈ Finset.Icc 0 (2 * (N : ℤ)), v k = M := by
  have hN : 1 ≤ N := hr.trans hrN
  have hright : ∀ d : ℕ, j₀ + (d : ℤ) ≤ 2 * (N : ℤ) → v (j₀ + (d : ℤ)) = M := by
    intro d
    induction d with
    | zero => intro _; simpa using hj₀M
    | succ d ih =>
      intro hd
      have hle : j₀ + (d : ℤ) ≤ 2 * (N : ℤ) - 1 := by omega
      have hj₀_ge : 1 ≤ j₀ := (mem_interiorIdx N j₀).mp hj₀ |>.1
      have hmem : j₀ + (d : ℤ) ∈ interiorIdx N := (mem_interiorIdx N _).mpr ⟨by omega, hle⟩
      have hprev : v (j₀ + (d : ℤ)) = M := ih (by omega)
      simpa [add_assoc] using (hstep _ hmem hprev).1
  have hleft : ∀ d : ℕ, 0 ≤ j₀ - (d : ℤ) → v (j₀ - (d : ℤ)) = M := by
    intro d
    induction d with
    | zero => intro _; simpa using hj₀M
    | succ d ih =>
      intro hd
      have hj₀_le : j₀ ≤ 2 * (N : ℤ) - 1 := (mem_interiorIdx N j₀).mp hj₀ |>.2
      have hge : 1 ≤ j₀ - (d : ℤ) := by omega
      have hmem : j₀ - (d : ℤ) ∈ interiorIdx N := (mem_interiorIdx N _).mpr ⟨hge, by omega⟩
      have hprev : v (j₀ - (d : ℤ)) = M := ih (by omega)
      have heq : j₀ - ((d + 1 : ℕ) : ℤ) = (j₀ - (d : ℤ)) - 1 := by push_cast; ring
      rw [heq]
      exact (hstep _ hmem hprev).2
  intro k hk
  rw [Finset.mem_Icc] at hk
  by_cases hkj : j₀ ≤ k
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, k = j₀ + (d : ℤ) := ⟨(k - j₀).toNat, by omega⟩
    rw [hd]; exact hright d (by omega)
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, k = j₀ - (d : ℤ) := ⟨(j₀ - k).toNat, by omega⟩
    rw [hd]; exact hleft d (by omega)

/-- If a discrete subharmonic grid function (`-discreteQNLOp ... v j ≤ 0` on `I_Ω`) attains its
global maximum on `I` at an interior node `j₀ ∈ I_Ω`, then `v` is constant across `Icc 0 (2N)`. -/
theorem discreteQNLOp_static_max_eq_of_interior {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {v : ℤ → ℝ}
    (hsub : ∀ j ∈ interiorIdx N, -discreteQNLOp N r (rescaledKernel (horizon N r) γ) v j ≤ 0)
    {j₀ : ℤ} (hj₀ : j₀ ∈ interiorIdx N)
    (hmax : v j₀ = (totalIdx N r).sup' (nonempty_totalIdx N r) v) :
    ∀ k ∈ Finset.Icc 0 (2 * (N : ℤ)),
      v k = (totalIdx N r).sup' (nonempty_totalIdx N r) v := by
  let M := (totalIdx N r).sup' (nonempty_totalIdx N r) v
  have hv_le : ∀ k ∈ totalIdx N r, v k ≤ M := fun k hk ↦ Finset.le_sup' v hk
  have hstep : ∀ j ∈ interiorIdx N, v j = M → v (j + 1) = M ∧ v (j - 1) = M :=
    fun j hj hjM ↦ discreteQNLOp_interior_neighbor_eq_max hr hrN hγ hv_le hj hjM
      (neg_nonpos.mp (hsub j hj))
  exact propagate_max_on_Icc hr hrN hstep hj₀ hmax

/-- Static discrete maximum principle (weak form) for `discreteQNLOp`:
if `-discreteQNLOp N r γ_δ v j ≤ 0` for all `j ∈ I_Ω`, then
`max_{i ∈ I} v i ≤ max_{i ∈ I_B} v i`. -/
theorem discreteQNLOp_static_dmp {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {v : ℤ → ℝ}
    (hsub : ∀ j ∈ interiorIdx N, -discreteQNLOp N r (rescaledKernel (horizon N r) γ) v j ≤ 0) :
    (totalIdx N r).sup' (nonempty_totalIdx N r) v ≤
      (bdryIdx N r).sup' (nonempty_bdryIdx N r) v := by
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_sup' (nonempty_totalIdx N r) v
  rcases mem_totalIdx N r i₀ |>.mp hi₀_mem with hi_int | hi_bdry
  · have hconst := discreteQNLOp_static_max_eq_of_interior hr hrN hγ hsub hi_int hi₀_eq.symm
    have h0_icc : (0 : ℤ) ∈ Finset.Icc 0 (2 * (N : ℤ)) :=
      Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h0_bdry : (0 : ℤ) ∈ bdryIdx N r := by simp only [mem_bdryIdx]; omega
    calc
      (totalIdx N r).sup' (nonempty_totalIdx N r) v = v 0 := (hconst 0 h0_icc).symm
      _ ≤ (bdryIdx N r).sup' (nonempty_bdryIdx N r) v := Finset.le_sup' v h0_bdry
  · rw [hi₀_eq]; exact Finset.le_sup' v hi_bdry

/-- **Static Discrete Maximum Principle (equality form)** for `discreteQNLOp`:
under `-discreteQNLOp N r γ_δ v j ≤ 0` on `I_Ω`, `max_{i ∈ I} v i = max_{i ∈ I_B} v i`. -/
theorem discreteQNLOp_static_dmp_eq {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {v : ℤ → ℝ}
    (hsub : ∀ j ∈ interiorIdx N, -discreteQNLOp N r (rescaledKernel (horizon N r) γ) v j ≤ 0) :
    (totalIdx N r).sup' (nonempty_totalIdx N r) v =
      (bdryIdx N r).sup' (nonempty_bdryIdx N r) v :=
  le_antisymm (discreteQNLOp_static_dmp hr hrN hγ hsub)
    (Finset.sup'_mono v (bdryIdx_subset_totalIdx N r) (nonempty_bdryIdx N r))

/-- **Strong Static Discrete Maximum Principle** for `discreteQNLOp`:
if `-discreteQNLOp N r γ_δ v j ≤ 0` on `I_Ω`, `v` attains its maximum on `I` at an interior node
`j₀ ∈ I_Ω`, and every second-moment weight `weight2 N γ_δ k` (`1 ≤ k ≤ r`) is strictly positive,
then `v` is constant across the entire stencil set `I`. -/
theorem discreteQNLOp_static_const_of_interior_max {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {v : ℤ → ℝ}
    (hsub : ∀ j ∈ interiorIdx N, -discreteQNLOp N r (rescaledKernel (horizon N r) γ) v j ≤ 0)
    (hwt : ∀ k ∈ Finset.Icc 1 r, 0 < weight2 N (rescaledKernel (horizon N r) γ) k)
    {j₀ : ℤ} (hj₀ : j₀ ∈ interiorIdx N)
    (hmax : v j₀ = (totalIdx N r).sup' (nonempty_totalIdx N r) v) :
    ∀ i ∈ totalIdx N r, v i = v 0 := by
  let M := (totalIdx N r).sup' (nonempty_totalIdx N r) v
  have hN : 1 ≤ N := hr.trans hrN
  have hv_le : ∀ k ∈ totalIdx N r, v k ≤ M := fun k hk ↦ Finset.le_sup' v hk
  have hicc := discreteQNLOp_static_max_eq_of_interior hr hrN hγ hsub hj₀ hmax
  have h0_eq : v 0 = M := hicc 0 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have h1_int : (1 : ℤ) ∈ interiorIdx N := (mem_interiorIdx N 1).mpr ⟨le_rfl, by omega⟩
  have h1_eq : v 1 = M := hicc 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hnl := (nonlocal_neighbor_eq_max hr hrN hγ hv_le h1_int (by exact_mod_cast hN) h1_eq
    (neg_nonpos.mp (hsub 1 h1_int))).2.2
  intro i hi
  rw [totalIdx_eq_Icc hN r, Finset.mem_Icc] at hi
  by_cases hi0 : 0 ≤ i
  · rw [hicc i (Finset.mem_Icc.mpr ⟨hi0, hi.2⟩), h0_eq]
  · have hi_neg : i ≤ -1 := by omega
    let k : ℕ := (1 - i).toNat
    have hk_mem : k ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hi_eq : i = 1 - (k : ℤ) := by omega
    rw [hi_eq, (hnl k hk_mem (hwt k hk_mem)).2, h0_eq]

private lemma discreteQNLOpSec4_interior_neighbor_eq_max {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N)
    (h2r : 2 * r ≤ N + 2) {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {v : ℤ → ℝ} {M : ℝ}
    (hv_le : ∀ k ∈ totalIdx N r, v k ≤ M)
    {j : ℤ} (hj : j ∈ interiorIdx N) (hjM : v j = M)
    (hsub : 0 ≤ discreteQNLOpSec4 N r (rescaledKernel (horizon N r) γ) v j) :
    v (j + 1) = M ∧ v (j - 1) = M := by
  have hN : 1 ≤ N := hr.trans hrN
  let γ_δ := rescaledKernel (horizon N r) γ
  by_cases hjN : j ≤ N
  · have hsub' : 0 ≤ discreteQNLOp N r γ_δ v j := by
      simpa [discreteQNLOp_of_le, discreteQNLOpSec4_of_le, hjN] using hsub
    exact discreteQNLOp_interior_neighbor_eq_max hr hrN hγ hv_le hj hjM hsub'
  · have hj_gt : (N : ℤ) < j := not_le.mp hjN
    by_cases hjr : j ≤ (N : ℤ) + r
    · have hle := discreteQNLOpSec4_transitional_le_discreteQNLOp hN (γ_δ := γ_δ) (v := v)
        hj_gt hjr
        (fun k hk ↦ by
          have hp := hv_le (j + k - 1) (add_sub_one_mem_totalIdx_of_transitional h2r hj hj_gt hk)
          have hm := hv_le (j - k + 1) (sub_add_one_mem_totalIdx_of_transitional hrN hj hj_gt hk)
          linarith)
        (fun k hk ↦ weight2_ge_mul_weight1 hγ hN hr (Finset.mem_Icc.mp hk).2)
      exact discreteQNLOp_interior_neighbor_eq_max hr hrN hγ hv_le hj hjM (hsub.trans hle)
    · have hjr_gt : (N : ℤ) + r < j := not_le.mp hjr
      have hsub' : 0 ≤ discreteQNLOp N r γ_δ v j := by
        simpa [discreteQNLOp_of_gt, discreteQNLOpSec4_of_gt, hjr_gt] using hsub
      exact discreteQNLOp_interior_neighbor_eq_max hr hrN hγ hv_le hj hjM hsub'

/-- Static discrete maximum principle (weak form) for `discreteQNLOpSec4`. -/
theorem discreteQNLOpSec4_static_dmp {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) (h2r : 2 * r ≤ N + 2)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {v : ℤ → ℝ}
    (hsub : ∀ j ∈ interiorIdx N,
      -discreteQNLOpSec4 N r (rescaledKernel (horizon N r) γ) v j ≤ 0) :
    (totalIdx N r).sup' (nonempty_totalIdx N r) v ≤
      (bdryIdx N r).sup' (nonempty_bdryIdx N r) v := by
  let M := (totalIdx N r).sup' (nonempty_totalIdx N r) v
  have hv_le : ∀ k ∈ totalIdx N r, v k ≤ M := fun k hk ↦ Finset.le_sup' v hk
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_sup' (nonempty_totalIdx N r) v
  rcases mem_totalIdx N r i₀ |>.mp hi₀_mem with hi_int | hi_bdry
  · have hstep : ∀ j ∈ interiorIdx N, v j = M → v (j + 1) = M ∧ v (j - 1) = M :=
      fun j hj hjM ↦ discreteQNLOpSec4_interior_neighbor_eq_max hr hrN h2r hγ hv_le hj hjM
        (neg_nonpos.mp (hsub j hj))
    have hconst := propagate_max_on_Icc hr hrN hstep hi_int hi₀_eq.symm
    have h0_icc : (0 : ℤ) ∈ Finset.Icc 0 (2 * (N : ℤ)) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h0_bdry : (0 : ℤ) ∈ bdryIdx N r := by simp only [mem_bdryIdx]; omega
    calc
      (totalIdx N r).sup' (nonempty_totalIdx N r) v = v 0 := (hconst 0 h0_icc).symm
      _ ≤ (bdryIdx N r).sup' (nonempty_bdryIdx N r) v := Finset.le_sup' v h0_bdry
  · rw [hi₀_eq]; exact Finset.le_sup' v hi_bdry

/-- **Strong Static Discrete Maximum Principle** for `discreteQNLOpSec4`:
an interior maximizer forces `v` to be constant on `Icc 0 (2N)`, and across all of `I` when all
second-moment weights `weight2 N γ_δ k` (`1 ≤ k ≤ r`) are strictly positive. -/
theorem discreteQNLOpSec4_static_const_of_interior_max {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N)
    (h2r : 2 * r ≤ N + 2) {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {v : ℤ → ℝ}
    (hsub : ∀ j ∈ interiorIdx N,
      -discreteQNLOpSec4 N r (rescaledKernel (horizon N r) γ) v j ≤ 0)
    (hwt : ∀ k ∈ Finset.Icc 1 r, 0 < weight2 N (rescaledKernel (horizon N r) γ) k)
    {j₀ : ℤ} (hj₀ : j₀ ∈ interiorIdx N)
    (hmax : v j₀ = (totalIdx N r).sup' (nonempty_totalIdx N r) v) :
    ∀ i ∈ totalIdx N r, v i = v 0 := by
  let M := (totalIdx N r).sup' (nonempty_totalIdx N r) v
  have hN : 1 ≤ N := hr.trans hrN
  have hv_le : ∀ k ∈ totalIdx N r, v k ≤ M := fun k hk ↦ Finset.le_sup' v hk
  have hstep : ∀ j ∈ interiorIdx N, v j = M → v (j + 1) = M ∧ v (j - 1) = M :=
    fun j hj hjM ↦ discreteQNLOpSec4_interior_neighbor_eq_max hr hrN h2r hγ hv_le hj hjM
      (neg_nonpos.mp (hsub j hj))
  have hicc := propagate_max_on_Icc hr hrN hstep hj₀ hmax
  have h0_eq : v 0 = M := hicc 0 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have h1_int : (1 : ℤ) ∈ interiorIdx N := (mem_interiorIdx N 1).mpr ⟨le_rfl, by omega⟩
  have h1_eq : v 1 = M := hicc 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hsub1 : 0 ≤ discreteQNLOp N r (rescaledKernel (horizon N r) γ) v 1 := by
    simpa [discreteQNLOp_of_le, discreteQNLOpSec4_of_le, hN] using neg_nonpos.mp (hsub 1 h1_int)
  have hnl := (nonlocal_neighbor_eq_max hr hrN hγ hv_le h1_int (by exact_mod_cast hN) h1_eq
    hsub1).2.2
  intro i hi
  rw [totalIdx_eq_Icc hN r, Finset.mem_Icc] at hi
  by_cases hi0 : 0 ≤ i
  · rw [hicc i (Finset.mem_Icc.mpr ⟨hi0, hi.2⟩), h0_eq]
  · have hi_neg : i ≤ -1 := by omega
    let k : ℕ := (1 - i).toNat
    have hk_mem : k ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hi_eq : i = 1 - (k : ℤ) := by omega
    rw [hi_eq, (hnl k hk_mem (hwt k hk_mem)).2, h0_eq]

end StaticDMP

/-! ### 3. Dynamic Discrete Maximum Principle (``) -/

section DynamicDMP

private lemma step_nonlocal_le_bound {N r N_T : ℕ} {T : ℝ} (hr : 1 ≤ r) (hrN : r ≤ N)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hcfl : Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {v : ℤ → ℝ} {M : ℝ}
    (hv_le : ∀ k ∈ totalIdx N r, v k ≤ M) {i : ℤ} (hi : i ∈ interiorIdx N) (hiN : i ≤ N) :
    v i + Δt T N_T * discreteQNLOp N r (rescaledKernel (horizon N r) γ) v i ≤ M := by
  have hN : 1 ≤ N := hr.trans hrN
  have hdt_pos : 0 < Δt T N_T := Δt_pos hT hNT
  have hdx_pos : 0 < Δx N := Δx_pos hN
  let γ_δ := rescaledKernel (horizon N r) γ
  let dt := Δt T N_T
  let dx := Δx N
  rw [discreteQNLOp_of_le N r γ_δ v hiN]
  let S : ℝ := ∑ j ∈ Finset.Icc 1 r, (weight2 N γ_δ j / (j : ℝ) ^ 2)
  have hS_le : S ≤ 1 := sum_Icc_le_sum_Icc_weight2 hγ hN hr
  have hdiag : 0 ≤ 1 - 2 * (dt / dx ^ 2) * S := by
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j hj ↦
      div_nonneg (weight2_nonneg (fun s ↦ rescaledKernel_nonneg hγ (horizon_nonneg N r) s) N j)
        (sq_nonneg _)
    nlinarith [div_nonneg hdt_pos.le (sq_nonneg dx)]
  have hexp :
      v i + dt * ∑ j ∈ Finset.Icc 1 r,
        (v (i + (j : ℤ)) - 2 * v i + v (i - (j : ℤ))) / ((j : ℝ) * dx) ^ 2 * weight2 N γ_δ j =
      (1 - 2 * (dt / dx ^ 2) * S) * v i +
        (dt / dx ^ 2) * ∑ j ∈ Finset.Icc 1 r,
          (v (i + (j : ℤ)) + v (i - (j : ℤ))) * (weight2 N γ_δ j / (j : ℝ) ^ 2) := by
    have hsplit :
        ∑ j ∈ Finset.Icc 1 r,
            (v (i + (j : ℤ)) - 2 * v i + v (i - (j : ℤ))) / ((j : ℝ) * dx) ^ 2 * weight2 N γ_δ j =
          dx⁻¹ ^ 2 * (∑ j ∈ Finset.Icc 1 r,
            (v (i + (j : ℤ)) + v (i - (j : ℤ))) * (weight2 N γ_δ j / (j : ℝ) ^ 2) -
              2 * v i * S) := by
      have hterm : ∀ j ∈ Finset.Icc 1 r,
          (v (i + (j : ℤ)) - 2 * v i + v (i - (j : ℤ))) / ((j : ℝ) * dx) ^ 2 * weight2 N γ_δ j =
            dx⁻¹ ^ 2 * ((v (i + (j : ℤ)) + v (i - (j : ℤ))) * (weight2 N γ_δ j / (j : ℝ) ^ 2)) -
              dx⁻¹ ^ 2 * (2 * v i * (weight2 N γ_δ j / (j : ℝ) ^ 2)) := by
        intro j hj
        have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
        have hdx0 : dx ≠ 0 := hdx_pos.ne'
        field_simp [hj0, hdx0]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [S]
      ring
    rw [hsplit]
    have hdx0 : dx ≠ 0 := hdx_pos.ne'
    field_simp [hdx0]
    ring
  have hsum_le :
      ∑ j ∈ Finset.Icc 1 r,
          (v (i + (j : ℤ)) + v (i - (j : ℤ))) * (weight2 N γ_δ j / (j : ℝ) ^ 2) ≤
        2 * M * S := by
    calc
      ∑ j ∈ Finset.Icc 1 r,
          (v (i + (j : ℤ)) + v (i - (j : ℤ))) * (weight2 N γ_δ j / (j : ℝ) ^ 2)
        ≤ ∑ j ∈ Finset.Icc 1 r, (2 * M) * (weight2 N γ_δ j / (j : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hp := hv_le (i + j) (add_mem_totalIdx_of_nonlocal hrN hi hiN hj)
          have hm := hv_le (i - j) (sub_mem_totalIdx_of_nonlocal hi hj)
          have hw : 0 ≤ weight2 N γ_δ j / (j : ℝ) ^ 2 :=
            div_nonneg
              (weight2_nonneg (fun s ↦ rescaledKernel_nonneg hγ (horizon_nonneg N r) s) N j)
              (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right (by linarith) hw
      _ = 2 * M * S := by rw [← Finset.mul_sum]
  have hi_le : v i ≤ M := hv_le i (interiorIdx_subset_totalIdx N r hi)
  have hlam : 0 ≤ dt / dx ^ 2 := div_nonneg hdt_pos.le (sq_nonneg dx)
  rw [hexp]
  calc
    (1 - 2 * (dt / dx ^ 2) * S) * v i +
        (dt / dx ^ 2) * ∑ j ∈ Finset.Icc 1 r,
          (v (i + (j : ℤ)) + v (i - (j : ℤ))) * (weight2 N γ_δ j / (j : ℝ) ^ 2)
      ≤ (1 - 2 * (dt / dx ^ 2) * S) * M + (dt / dx ^ 2) * (2 * M * S) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hi_le hdiag)
          (mul_le_mul_of_nonneg_left hsum_le hlam)
    _ = M := by ring

private lemma step_local_le_bound {N r N_T : ℕ} {T : ℝ} (hr : 1 ≤ r) (hrN : r ≤ N)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hcfl : Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4)
    {v : ℤ → ℝ} {M : ℝ} (hv_le : ∀ k ∈ totalIdx N r, v k ≤ M)
    {i : ℤ} (hi : i ∈ interiorIdx N) :
    v i + Δt T N_T * ((v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2) ≤ M := by
  have hN : 1 ≤ N := hr.trans hrN
  let dt := Δt T N_T
  let dx := Δx N
  have hdx_pos : 0 < dx := Δx_pos hN
  have hlam_nonneg : 0 ≤ dt / dx ^ 2 := div_nonneg (Δt_pos hT hNT).le (sq_nonneg dx)
  have hdiag : 0 ≤ 1 - 2 * (dt / dx ^ 2) := by linarith
  have hexp :
      v i + dt * ((v (i + 1) - 2 * v i + v (i - 1)) / dx ^ 2) =
        (1 - 2 * (dt / dx ^ 2)) * v i + (dt / dx ^ 2) * (v (i + 1) + v (i - 1)) := by
    have hdx0 : dx ≠ 0 := hdx_pos.ne'
    field_simp [hdx0]; ring
  have hi_le : v i ≤ M := hv_le i (interiorIdx_subset_totalIdx N r hi)
  have hp1 : v (i + 1) ≤ M := hv_le (i + 1) (add_one_mem_totalIdx_of_interior hr hi)
  have hm1 : v (i - 1) ≤ M := hv_le (i - 1) (sub_one_mem_totalIdx_of_interior hr hi)
  rw [hexp]
  calc
    (1 - 2 * (dt / dx ^ 2)) * v i + (dt / dx ^ 2) * (v (i + 1) + v (i - 1))
      ≤ (1 - 2 * (dt / dx ^ 2)) * M + (dt / dx ^ 2) * (M + M) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hi_le hdiag)
          (mul_le_mul_of_nonneg_left (by linarith) hlam_nonneg)
    _ = M := by ring

private lemma transitional_AA_le_one {N r N_T : ℕ} {T : ℝ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hcfl : Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {i : ℤ} (hiN : (N : ℤ) < i) (hir : i ≤ (N : ℤ) + r) :
    (Δt T N_T / (Δx N) ^ 2) *
      (∑ k ∈ Finset.Icc ((i - N).toNat + 1) r,
          weight2 N (rescaledKernel (horizon N r) γ) k / ((k : ℝ) - 1) ^ 2 +
        2 * ((∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * rescaledKernel (horizon N r) γ s) +
          gridPt N i * ∫ s in (gridPt N i)..(horizon N r), s * rescaledKernel (horizon N r) γ s) +
        Δx N * ∫ s in (gridPt N i)..(horizon N r), s * rescaledKernel (horizon N r) γ s) ≤ 1 := by
  let γ_δ := rescaledKernel (horizon N r) γ
  let dx := Δx N
  let dt := Δt T N_T
  have hdx_pos : 0 < dx := Δx_pos hN
  have hδ : 0 < horizon N r := horizon_pos hN hr
  have hsum1 :
      ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s =
        ∑ k ∈ Finset.Icc ((i - N).toNat + 1) r, weight1 N γ_δ k :=
    (sum_weight1_eq_integral_gridPt_horizon hγ hN hr hiN.le hir).symm
  have hsum2 :
      ∫ s in (gridPt N i)..(horizon N r), s ^ 2 * γ_δ s =
        ∑ k ∈ Finset.Icc ((i - N).toNat + 1) r, weight2 N γ_δ k :=
    (sum_weight2_eq_integral_gridPt_horizon_of_integrable hiN.le hir
      (intervalIntegrable_sq_mul_rescaledKernel hγ hδ (gridPt_nonneg_of_le hiN.le)
        (gridPt_le_horizon_of_le hir) le_rfl)).symm
  have hsum0 :
      (∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
        ∫ s in (gridPt N i)..(horizon N r), s ^ 2 * γ_δ s = 1 := by
    dsimp only [γ_δ]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sq_mul_rescaledKernel hγ hδ le_rfl (gridPt_nonneg_of_le hiN.le)
        (gridPt_le_horizon_of_le hir))
      (intervalIntegrable_sq_mul_rescaledKernel hγ hδ (gridPt_nonneg_of_le hiN.le)
        (gridPt_le_horizon_of_le hir) le_rfl),
      integral_zero_horizon_sq_mul_rescaledKernel hγ hδ]
  have hterm_le : ∀ k ∈ Finset.Icc ((i - N).toNat + 1) r,
      weight2 N γ_δ k / ((k : ℝ) - 1) ^ 2 +
        (2 * gridPt N i + dx) * weight1 N γ_δ k ≤ 4 * weight2 N γ_δ k := by
    intro k hk
    have hk_mem := Finset.mem_Icc.mp hk
    have hk_ge2 : 2 ≤ k := by omega
    have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
      linarith
    have hw2_le : weight2 N γ_δ k / ((k : ℝ) - 1) ^ 2 ≤ weight2 N γ_δ k :=
      div_le_self (weight2_nonneg (fun s ↦ rescaledKernel_nonneg hγ (horizon_nonneg N r) s) N k)
        (by nlinarith)
    have hwt_cmp := weight2_ge_mul_weight1 hγ hN hr hk_mem.2
    have hk_sub_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hk_sub_cast] at hwt_cmp
    have hgrid_eq : gridPt N i = ((i - N).toNat : ℝ) * dx := by
      rw [gridPt_apply]; congr 1; exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
    have hcoeff_le : 2 * gridPt N i + dx ≤ 3 * (((k : ℝ) - 1) * dx) := by
      rw [hgrid_eq]
      have hk0_le : ((i - N).toNat : ℝ) ≤ (k : ℝ) - 1 := by
        have : (i - N).toNat + 1 ≤ k := hk_mem.1
        have hnat : ((i - N).toNat : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      have h1dx : dx ≤ ((k : ℝ) - 1) * dx := le_mul_of_one_le_left hdx_pos.le hk1_ge1
      have h2dx : 2 * (((i - N).toNat : ℝ) * dx) ≤ 2 * (((k : ℝ) - 1) * dx) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk0_le hdx_pos.le) (by norm_num)
      linarith
    have hw1_nonneg : 0 ≤ weight1 N γ_δ k :=
      weight1_nonneg (fun s ↦ rescaledKernel_nonneg hγ (horizon_nonneg N r) s) N k
    have hw1_le : (2 * gridPt N i + dx) * weight1 N γ_δ k ≤ 3 * weight2 N γ_δ k := by
      calc
        (2 * gridPt N i + dx) * weight1 N γ_δ k
          ≤ (3 * (((k : ℝ) - 1) * dx)) * weight1 N γ_δ k :=
            mul_le_mul_of_nonneg_right hcoeff_le hw1_nonneg
        _ = 3 * ((((k : ℝ) - 1) * dx) * weight1 N γ_δ k) := by ring
        _ ≤ 3 * weight2 N γ_δ k := mul_le_mul_of_nonneg_left hwt_cmp (by norm_num)
    linarith
  have hinner :
      ∑ k ∈ Finset.Icc ((i - N).toNat + 1) r, weight2 N γ_δ k / ((k : ℝ) - 1) ^ 2 +
        2 * ((∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
          gridPt N i * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) +
        dx * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s ≤ 4 := by
    rw [hsum1, Finset.mul_sum, Finset.mul_sum]
    have hrearr :
        ∑ k ∈ Finset.Icc ((i - N).toNat + 1) r, weight2 N γ_δ k / ((k : ℝ) - 1) ^ 2 +
          2 * ((∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
            ∑ k ∈ Finset.Icc ((i - N).toNat + 1) r, gridPt N i * weight1 N γ_δ k) +
          ∑ k ∈ Finset.Icc ((i - N).toNat + 1) r, dx * weight1 N γ_δ k =
        ∑ k ∈ Finset.Icc ((i - N).toNat + 1) r,
            (weight2 N γ_δ k / ((k : ℝ) - 1) ^ 2 + (2 * gridPt N i + dx) * weight1 N γ_δ k) +
          2 * ∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s := by
      have hcomb :
          ∑ k ∈ Finset.Icc ((i - N).toNat + 1) r,
              (weight2 N γ_δ k / ((k : ℝ) - 1) ^ 2 + (2 * gridPt N i + dx) * weight1 N γ_δ k) =
            ∑ k ∈ Finset.Icc ((i - N).toNat + 1) r, weight2 N γ_δ k / ((k : ℝ) - 1) ^ 2 +
              2 * ∑ k ∈ Finset.Icc ((i - N).toNat + 1) r, gridPt N i * weight1 N γ_δ k +
              ∑ k ∈ Finset.Icc ((i - N).toNat + 1) r, dx * weight1 N γ_δ k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hcomb]; ring
    rw [hrearr]
    have hle_sum :
        ∑ k ∈ Finset.Icc ((i - N).toNat + 1) r,
            (weight2 N γ_δ k / ((k : ℝ) - 1) ^ 2 + (2 * gridPt N i + dx) * weight1 N γ_δ k) ≤
          4 * ∫ s in (gridPt N i)..(horizon N r), s ^ 2 * γ_δ s := by
      rw [hsum2, Finset.mul_sum]
      exact Finset.sum_le_sum hterm_le
    have h0_nn : 0 ≤ ∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s :=
      integral_zero_gridPt_sq_nonneg hγ hiN.le
    linarith
  have hlam_nn : 0 ≤ dt / dx ^ 2 := div_nonneg (Δt_pos hT hNT).le (sq_nonneg dx)
  calc
    (dt / dx ^ 2) *
        (∑ k ∈ Finset.Icc ((i - N).toNat + 1) r, weight2 N γ_δ k / ((k : ℝ) - 1) ^ 2 +
          2 * ((∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
            gridPt N i * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) +
          dx * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s)
      ≤ (dt / dx ^ 2) * 4 := mul_le_mul_of_nonneg_left hinner hlam_nn
    _ ≤ (1 / 4) * 4 := mul_le_mul_of_nonneg_right hcfl (by norm_num)
    _ = 1 := by norm_num

private lemma step_transitional_le_bound {N r N_T : ℕ} {T : ℝ} (hr : 1 ≤ r) (hrN : r ≤ N)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hcfl : Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {v : ℤ → ℝ} {M : ℝ}
    (hv_le : ∀ k ∈ totalIdx N r, v k ≤ M) {i : ℤ} (hi : i ∈ interiorIdx N)
    (hiN : (N : ℤ) < i) (hir : i ≤ (N : ℤ) + r) :
    v i + Δt T N_T * discreteQNLOp N r (rescaledKernel (horizon N r) γ) v i ≤ M := by
  have hN : 1 ≤ N := hr.trans hrN
  let γ_δ := rescaledKernel (horizon N r) γ
  let dt := Δt T N_T
  let dx := Δx N
  have hdt_pos : 0 < dt := Δt_pos hT hNT
  have hdx_pos : 0 < dx := Δx_pos hN
  rw [discreteQNLOp_transitional_eq_simplified N r γ_δ v hiN hir]
  let S := Finset.Icc ((i - N).toNat + 1) r
  let I1 := ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s
  let I2 := (∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) + gridPt N i * I1
  let C : ℕ → ℝ := fun k ↦ dt / (((k : ℝ) - 1) * dx) * weight1 N γ_δ k
  let D : ℝ := dt / dx * I1 + dt / dx ^ 2 * I2
  let E : ℝ := dt / dx ^ 2 * I2
  let sumC : ℝ := ∑ k ∈ S, C k
  let A : ℝ := 1 - (sumC + D + E)
  have hI1_nn : 0 ≤ I1 := integral_gridPt_horizon_mul_nonneg hγ hiN.le hir
  have hI2_nn : 0 ≤ I2 :=
    add_nonneg (integral_zero_gridPt_sq_nonneg hγ hiN.le)
      (mul_nonneg (gridPt_nonneg_of_le hiN.le) hI1_nn)
  have hC_nn : ∀ k ∈ S, 0 ≤ C k := fun k hk ↦ by
    have hk2 : 2 ≤ k := by simp only [S, Finset.mem_Icc] at hk; omega
    have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    exact mul_nonneg (div_nonneg hdt_pos.le (mul_nonneg hk1 hdx_pos.le))
      (weight1_nonneg (fun s ↦ rescaledKernel_nonneg hγ (horizon_nonneg N r) s) N k)
  have hD_nn : 0 ≤ D :=
    add_nonneg (mul_nonneg (div_nonneg hdt_pos.le hdx_pos.le) hI1_nn)
      (mul_nonneg (div_nonneg hdt_pos.le (sq_nonneg dx)) hI2_nn)
  have hE_nn : 0 ≤ E := mul_nonneg (div_nonneg hdt_pos.le (sq_nonneg dx)) hI2_nn
  have hsumC_le : sumC ≤ (dt / dx ^ 2) * ∑ k ∈ S, weight2 N γ_δ k / ((k : ℝ) - 1) ^ 2 := by
    dsimp only [sumC, C]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_mem := Finset.mem_Icc.mp hk
    have hk2 : 2 ≤ k := by omega
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have hwt := weight2_ge_mul_weight1 hγ hN hr hk_mem.2
    have hk_sub_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hk_sub_cast] at hwt
    have hfac : dt / (((k : ℝ) - 1) * dx) * weight1 N γ_δ k =
        (dt / dx ^ 2) / ((k : ℝ) - 1) ^ 2 * ((((k : ℝ) - 1) * dx) * weight1 N γ_δ k) := by
      have hdx0 : dx ≠ 0 := hdx_pos.ne'
      have hk10 : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
      field_simp [hdx0, hk10]
    rw [hfac]
    have hcoeff_nn : 0 ≤ (dt / dx ^ 2) / ((k : ℝ) - 1) ^ 2 :=
      div_nonneg (div_nonneg hdt_pos.le (sq_nonneg dx)) (sq_nonneg _)
    calc
      (dt / dx ^ 2) / ((k : ℝ) - 1) ^ 2 * ((((k : ℝ) - 1) * dx) * weight1 N γ_δ k)
        ≤ (dt / dx ^ 2) / ((k : ℝ) - 1) ^ 2 * weight2 N γ_δ k :=
          mul_le_mul_of_nonneg_left hwt hcoeff_nn
      _ = (dt / dx ^ 2) * (weight2 N γ_δ k / ((k : ℝ) - 1) ^ 2) := by ring
  have hAA_le : sumC + D + E ≤ 1 := by
    have hDE : D + E = (dt / dx ^ 2) * (2 * I2 + dx * I1) := by
      have hdx0 : dx ≠ 0 := hdx_pos.ne'
      dsimp only [D, E]
      field_simp [hdx0]; ring
    have hbound := transitional_AA_le_one hN hr hT hNT hcfl hγ hiN hir
    linarith
  have hA_nn : 0 ≤ A := by dsimp only [A]; linarith
  have hexp :
      v i + dt * (∑ k ∈ S, (v (i - (k : ℤ) + 1) - v i) / (((k : ℝ) - 1) * dx) * weight1 N γ_δ k +
          I1 * ((v (i + 1) - v i) / dx) + I2 * ((v (i + 1) - 2 * v i + v (i - 1)) / dx ^ 2)) =
        A * v i + ∑ k ∈ S, C k * v (i - (k : ℤ) + 1) + D * v (i + 1) + E * v (i - 1) := by
    have hsum_split :
        dt * ∑ k ∈ S, (v (i - (k : ℤ) + 1) - v i) / (((k : ℝ) - 1) * dx) * weight1 N γ_δ k =
          ∑ k ∈ S, C k * v (i - (k : ℤ) + 1) - sumC * v i := by
      rw [Finset.mul_sum]
      dsimp only [sumC, C]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : 2 ≤ k := by simp only [S, Finset.mem_Icc] at hk; omega
      have hk10 : (k : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      have hdx0 : dx ≠ 0 := hdx_pos.ne'
      field_simp [hk10, hdx0]
    have hdx0 : dx ≠ 0 := hdx_pos.ne'
    dsimp only [A, D, E]
    rw [mul_add, mul_add, hsum_split]
    field_simp [hdx0]; ring
  have hsum_le : ∑ k ∈ S, C k * v (i - (k : ℤ) + 1) ≤ sumC * M := by
    calc
      ∑ k ∈ S, C k * v (i - (k : ℤ) + 1) ≤ ∑ k ∈ S, C k * M := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (hv_le (i - k + 1) (sub_add_one_mem_totalIdx_of_transitional hrN hi hiN hk)) (hC_nn k hk)
      _ = sumC * M := by dsimp only [sumC]; rw [Finset.sum_mul]
  have hi_le : v i ≤ M := hv_le i (interiorIdx_subset_totalIdx N r hi)
  have hp1 : v (i + 1) ≤ M := hv_le (i + 1) (add_one_mem_totalIdx_of_interior hr hi)
  have hm1 : v (i - 1) ≤ M := hv_le (i - 1) (sub_one_mem_totalIdx_of_interior hr hi)
  change v i + dt * (∑ k ∈ S, (v (i - (k : ℤ) + 1) - v i) / (((k : ℝ) - 1) * dx) * weight1 N γ_δ k +
      I1 * ((v (i + 1) - v i) / dx) + I2 * ((v (i + 1) - 2 * v i + v (i - 1)) / dx ^ 2)) ≤ M
  rw [hexp]
  calc
    A * v i + ∑ k ∈ S, C k * v (i - (k : ℤ) + 1) + D * v (i + 1) + E * v (i - 1)
      ≤ A * M + sumC * M + D * M + E * M := by
        exact add_le_add
          (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi_le hA_nn) hsum_le)
            (mul_le_mul_of_nonneg_left hp1 hD_nn))
          (mul_le_mul_of_nonneg_left hm1 hE_nn)
    _ = M := by dsimp only [A]; ring

private lemma stepSec4_transitional_le_bound {N r N_T : ℕ} {T : ℝ} (hr : 1 ≤ r) (hrN : r ≤ N)
    (h2r : 2 * r ≤ N + 2) (hT : 0 < T) (hNT : 1 ≤ N_T) (hcfl : Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {v : ℤ → ℝ} {M : ℝ}
    (hv_le : ∀ k ∈ totalIdx N r, v k ≤ M) {i : ℤ} (hi : i ∈ interiorIdx N)
    (hiN : (N : ℤ) < i) (hir : i ≤ (N : ℤ) + r) :
    v i + Δt T N_T * discreteQNLOpSec4 N r (rescaledKernel (horizon N r) γ) v i ≤ M := by
  have hN : 1 ≤ N := hr.trans hrN
  let γ_δ := rescaledKernel (horizon N r) γ
  let dt := Δt T N_T
  let dx := Δx N
  have hdt_pos : 0 < dt := Δt_pos hT hNT
  have hdx_pos : 0 < dx := Δx_pos hN
  rw [discreteQNLOpSec4_of_gt_of_le N r γ_δ v hiN hir]
  let S := Finset.Icc ((i - N).toNat + 1) r
  let I1 := ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s
  let I2 := (∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) + gridPt N i * I1
  let B : ℕ → ℝ := fun k ↦ dt / (2 * dx ^ 2 * ((k : ℝ) - 1) ^ 2) * weight2 N γ_δ k -
    dt / (2 * dx * ((k : ℝ) - 1)) * weight1 N γ_δ k
  let C : ℕ → ℝ := fun k ↦ dt / (2 * dx ^ 2 * ((k : ℝ) - 1) ^ 2) * weight2 N γ_δ k +
    dt / (2 * dx * ((k : ℝ) - 1)) * weight1 N γ_δ k
  let D : ℝ := dt / dx * I1 + dt / dx ^ 2 * I2
  let E : ℝ := dt / dx ^ 2 * I2
  let sumBC : ℝ := ∑ k ∈ S, (B k + C k)
  let A : ℝ := 1 - (sumBC + D + E)
  have hI1_nn : 0 ≤ I1 := integral_gridPt_horizon_mul_nonneg hγ hiN.le hir
  have hI2_nn : 0 ≤ I2 :=
    add_nonneg (integral_zero_gridPt_sq_nonneg hγ hiN.le)
      (mul_nonneg (gridPt_nonneg_of_le hiN.le) hI1_nn)
  have hB_nn : ∀ k ∈ S, 0 ≤ B k := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk
    have hk2 : 2 ≤ k := by omega
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have hwt := weight2_ge_mul_weight1 hγ hN hr hk_mem.2
    have hk_sub_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hk_sub_cast] at hwt
    have hden_pos : 0 < 2 * dx ^ 2 * ((k : ℝ) - 1) ^ 2 := by positivity
    have hle : dt / (2 * dx * ((k : ℝ) - 1)) * weight1 N γ_δ k ≤
        dt / (2 * dx ^ 2 * ((k : ℝ) - 1) ^ 2) * weight2 N γ_δ k := by
      have hfac : dt / (2 * dx * ((k : ℝ) - 1)) * weight1 N γ_δ k =
          dt / (2 * dx ^ 2 * ((k : ℝ) - 1) ^ 2) * ((((k : ℝ) - 1) * dx) * weight1 N γ_δ k) := by
        field_simp [hdx_pos.ne', hk1_pos.ne']
      rw [hfac]
      exact mul_le_mul_of_nonneg_left hwt (div_nonneg hdt_pos.le hden_pos.le)
    dsimp only [B]; linarith
  have hC_nn : ∀ k ∈ S, 0 ≤ C k := fun k hk ↦ by
    have hk2 : 2 ≤ k := by simp only [S, Finset.mem_Icc] at hk; omega
    have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    exact add_nonneg
      (mul_nonneg (div_nonneg hdt_pos.le (by positivity))
        (weight2_nonneg (fun s ↦ rescaledKernel_nonneg hγ (horizon_nonneg N r) s) N k))
      (mul_nonneg (div_nonneg hdt_pos.le (mul_nonneg (mul_nonneg two_pos.le hdx_pos.le) hk1_nn))
        (weight1_nonneg (fun s ↦ rescaledKernel_nonneg hγ (horizon_nonneg N r) s) N k))
  have hD_nn : 0 ≤ D :=
    add_nonneg (mul_nonneg (div_nonneg hdt_pos.le hdx_pos.le) hI1_nn)
      (mul_nonneg (div_nonneg hdt_pos.le (sq_nonneg dx)) hI2_nn)
  have hE_nn : 0 ≤ E := mul_nonneg (div_nonneg hdt_pos.le (sq_nonneg dx)) hI2_nn
  have hsumBC_eq : sumBC = (dt / dx ^ 2) * ∑ k ∈ S, weight2 N γ_δ k / ((k : ℝ) - 1) ^ 2 := by
    dsimp only [sumBC]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := by simp only [S, Finset.mem_Icc] at hk; omega
    have hk10 : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    dsimp only [B, C]
    field_simp [hdx_pos.ne', hk10]; ring
  have hAA_le : sumBC + D + E ≤ 1 := by
    rw [hsumBC_eq]
    have hDE : D + E = (dt / dx ^ 2) * (2 * I2 + dx * I1) := by
      dsimp only [D, E]; field_simp [hdx_pos.ne']; ring
    have hbound := transitional_AA_le_one hN hr hT hNT hcfl hγ hiN hir
    linarith
  have hA_nn : 0 ≤ A := by dsimp only [A]; linarith
  have hexp :
      v i + dt * (∑ k ∈ S, (v (i + (k : ℤ) - 1) - 2 * v i + v (i - (k : ℤ) + 1)) /
            (2 * (((k : ℝ) - 1) * dx) ^ 2) * weight2 N γ_δ k -
          ∑ k ∈ S, (v (i + (k : ℤ) - 1) - v (i - (k : ℤ) + 1)) /
            (2 * ((k : ℝ) - 1) * dx) * weight1 N γ_δ k +
          I1 * ((v (i + 1) - v i) / dx) + I2 * ((v (i + 1) - 2 * v i + v (i - 1)) / dx ^ 2)) =
        A * v i + ∑ k ∈ S, (B k * v (i + (k : ℤ) - 1) + C k * v (i - (k : ℤ) + 1)) +
          D * v (i + 1) + E * v (i - 1) := by
    have hsums :
        dt * (∑ k ∈ S, (v (i + (k : ℤ) - 1) - 2 * v i + v (i - (k : ℤ) + 1)) /
              (2 * (((k : ℝ) - 1) * dx) ^ 2) * weight2 N γ_δ k -
            ∑ k ∈ S, (v (i + (k : ℤ) - 1) - v (i - (k : ℤ) + 1)) /
              (2 * ((k : ℝ) - 1) * dx) * weight1 N γ_δ k) =
          ∑ k ∈ S, (B k * v (i + (k : ℤ) - 1) + C k * v (i - (k : ℤ) + 1)) - sumBC * v i := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      dsimp only [sumBC]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : 2 ≤ k := by simp only [S, Finset.mem_Icc] at hk; omega
      have hk10 : (k : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      dsimp only [B, C]
      field_simp [hdx_pos.ne', hk10]; ring
    dsimp only [A, D, E]
    rw [mul_add, mul_add, hsums]
    field_simp [hdx_pos.ne']
    ring
  have hsum_le : ∑ k ∈ S, (B k * v (i + (k : ℤ) - 1) + C k * v (i - (k : ℤ) + 1)) ≤ sumBC * M := by
    calc
      ∑ k ∈ S, (B k * v (i + (k : ℤ) - 1) + C k * v (i - (k : ℤ) + 1))
        ≤ ∑ k ∈ S, (B k + C k) * M := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hp := hv_le (i + k - 1) (add_sub_one_mem_totalIdx_of_transitional h2r hi hiN hk)
          have hm := hv_le (i - k + 1) (sub_add_one_mem_totalIdx_of_transitional hrN hi hiN hk)
          have hle1 := mul_le_mul_of_nonneg_left hp (hB_nn k hk)
          have hle2 := mul_le_mul_of_nonneg_left hm (hC_nn k hk)
          linarith
      _ = sumBC * M := by dsimp only [sumBC]; rw [Finset.sum_mul]
  have hi_le : v i ≤ M := hv_le i (interiorIdx_subset_totalIdx N r hi)
  have hp1 : v (i + 1) ≤ M := hv_le (i + 1) (add_one_mem_totalIdx_of_interior hr hi)
  have hm1 : v (i - 1) ≤ M := hv_le (i - 1) (sub_one_mem_totalIdx_of_interior hr hi)
  change v i + dt * (∑ k ∈ S, (v (i + (k : ℤ) - 1) - 2 * v i + v (i - (k : ℤ) + 1)) /
        (2 * (((k : ℝ) - 1) * dx) ^ 2) * weight2 N γ_δ k -
      ∑ k ∈ S, (v (i + (k : ℤ) - 1) - v (i - (k : ℤ) + 1)) /
        (2 * ((k : ℝ) - 1) * dx) * weight1 N γ_δ k +
      I1 * ((v (i + 1) - v i) / dx) + I2 * ((v (i + 1) - 2 * v i + v (i - 1)) / dx ^ 2)) ≤ M
  rw [hexp]
  calc
    A * v i + ∑ k ∈ S, (B k * v (i + (k : ℤ) - 1) + C k * v (i - (k : ℤ) + 1)) +
        D * v (i + 1) + E * v (i - 1)
      ≤ A * M + sumBC * M + D * M + E * M := by
        exact add_le_add
          (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi_le hA_nn) hsum_le)
            (mul_le_mul_of_nonneg_left hp1 hD_nn))
          (mul_le_mul_of_nonneg_left hm1 hE_nn)
    _ = M := by dsimp only [A]; ring

/-- Dynamic discrete maximum principle (upper-bound form) for `IsDiscreteQNLSolution`:
under `Δt / Δx^2 ≤ 1 / 4` and `f ≤ 0`, any uniform upper bound `M` on the initial data `g`
over `I` and boundary data `q` over `I_B × {0, ..., N_T}` propagates to `u i n ≤ M` for all
`n ≤ N_T` and `i ∈ I`. -/
theorem discreteQNLOp_dynamic_dmp {N r N_T : ℕ} {T : ℝ} (hr : 1 ≤ r) (hrN : r ≤ N)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hcfl : Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u f : ℤ → ℕ → ℝ} {g : ℤ → ℝ} {q : ℤ → ℕ → ℝ}
    (hu : IsDiscreteQNLSolution N r N_T T (rescaledKernel (horizon N r) γ) u f g q)
    (hf : ∀ i ∈ interiorIdx N, ∀ n < N_T, f i n ≤ 0) {M : ℝ}
    (hg : ∀ i ∈ totalIdx N r, g i ≤ M) (hq : ∀ i ∈ bdryIdx N r, ∀ n ≤ N_T, q i n ≤ M) :
    ∀ n ≤ N_T, ∀ i ∈ totalIdx N r, u i n ≤ M := by
  intro n hn
  induction n with
  | zero =>
    intro i hi
    rw [hu.ic i hi]
    exact hg i hi
  | succ m ih =>
    have hm_lt : m < N_T := Nat.lt_of_succ_le hn
    have hm_le : ∀ k ∈ totalIdx N r, u k m ≤ M := ih hm_lt.le
    intro i hi
    rcases mem_totalIdx N r i |>.mp hi with hi_int | hi_bdry
    · rw [hu.step_eq hT hNT hi_int hm_lt]
      have hf_le : Δt T N_T * f i m ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Δt_nonneg hT.le N_T) (hf i hi_int m hm_lt)
      have hstep_le : u i m +
          Δt T N_T * discreteQNLOp N r (rescaledKernel (horizon N r) γ) (fun k ↦ u k m) i ≤ M := by
        by_cases hiN : i ≤ N
        · exact step_nonlocal_le_bound hr hrN hT hNT hcfl hγ hm_le hi_int hiN
        · have hiN' : (N : ℤ) < i := not_le.mp hiN
          by_cases hir : i ≤ (N : ℤ) + r
          · exact step_transitional_le_bound hr hrN hT hNT hcfl hγ hm_le hi_int hiN' hir
          · rw [discreteQNLOp_of_gt N r _ _ (not_le.mp hir)]
            exact step_local_le_bound hr hrN hT hNT hcfl hm_le hi_int
      linarith
    · rw [hu.bc i hi_bdry (m + 1)]
      exact hq i hi_bdry (m + 1) hn

/-- Dynamic discrete maximum principle (supremum form) for `IsDiscreteQNLSolution`. -/
theorem discreteQNLOp_dynamic_dmp_sup {N r N_T : ℕ} {T : ℝ} (hr : 1 ≤ r) (hrN : r ≤ N)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hcfl : Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u f : ℤ → ℕ → ℝ} {g : ℤ → ℝ} {q : ℤ → ℕ → ℝ}
    (hu : IsDiscreteQNLSolution N r N_T T (rescaledKernel (horizon N r) γ) u f g q)
    (hf : ∀ i ∈ interiorIdx N, ∀ n < N_T, f i n ≤ 0) :
    ∀ n ≤ N_T, ∀ i ∈ totalIdx N r,
      u i n ≤ max ((totalIdx N r).sup' (nonempty_totalIdx N r) g)
        ((bdryIdx N r ×ˢ Finset.range (N_T + 1)).sup'
          ((nonempty_bdryIdx N r).product ⟨0, Finset.mem_range.mpr (Nat.succ_pos N_T)⟩)
          (fun p ↦ q p.1 p.2)) := by
  refine discreteQNLOp_dynamic_dmp hr hrN hT hNT hcfl hγ hu hf ?_ ?_
  · intro i hi; exact le_max_of_le_left (Finset.le_sup' g hi)
  · intro i hi n hn
    let p : ℤ × ℕ := (i, n)
    change q p.1 p.2 ≤ _
    exact le_max_of_le_right
      (Finset.le_sup' (fun p : ℤ × ℕ ↦ q p.1 p.2)
        (Finset.mem_product.mpr ⟨hi, Finset.mem_range.mpr (Nat.lt_add_one_iff.mpr hn)⟩))

/-- Dynamic discrete maximum principle (upper-bound form) for `IsDiscreteQNLSolutionSec4`. -/
theorem discreteQNLOpSec4_dynamic_dmp {N r N_T : ℕ} {T : ℝ} (hr : 1 ≤ r) (hrN : r ≤ N)
    (h2r : 2 * r ≤ N + 2) (hT : 0 < T) (hNT : 1 ≤ N_T) (hcfl : Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u f : ℤ → ℕ → ℝ} {g : ℤ → ℝ} {q : ℤ → ℕ → ℝ}
    (hu : IsDiscreteQNLSolutionSec4 N r N_T T (rescaledKernel (horizon N r) γ) u f g q)
    (hf : ∀ i ∈ interiorIdx N, ∀ n < N_T, f i n ≤ 0) {M : ℝ}
    (hg : ∀ i ∈ totalIdx N r, g i ≤ M) (hq : ∀ i ∈ bdryIdx N r, ∀ n ≤ N_T, q i n ≤ M) :
    ∀ n ≤ N_T, ∀ i ∈ totalIdx N r, u i n ≤ M := by
  intro n hn
  induction n with
  | zero =>
    intro i hi; rw [hu.ic i hi]; exact hg i hi
  | succ m ih =>
    have hm_lt : m < N_T := Nat.lt_of_succ_le hn
    have hm_le : ∀ k ∈ totalIdx N r, u k m ≤ M := ih hm_lt.le
    intro i hi
    rcases mem_totalIdx N r i |>.mp hi with hi_int | hi_bdry
    · rw [hu.step_eq hT hNT hi_int hm_lt]
      have hf_le : Δt T N_T * f i m ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Δt_nonneg hT.le N_T) (hf i hi_int m hm_lt)
      have hstep_le : u i m +
          Δt T N_T * discreteQNLOpSec4 N r (rescaledKernel (horizon N r) γ)
            (fun k ↦ u k m) i ≤ M := by
        by_cases hiN : i ≤ N
        · simpa [discreteQNLOpSec4_of_le, discreteQNLOp_of_le, hiN] using
            step_nonlocal_le_bound hr hrN hT hNT hcfl hγ hm_le hi_int hiN
        · have hiN' : (N : ℤ) < i := not_le.mp hiN
          by_cases hir : i ≤ (N : ℤ) + r
          · exact stepSec4_transitional_le_bound hr hrN h2r hT hNT hcfl hγ hm_le hi_int hiN' hir
          · rw [discreteQNLOpSec4_of_gt N r _ _ (not_le.mp hir)]
            exact step_local_le_bound hr hrN hT hNT hcfl hm_le hi_int
      linarith
    · rw [hu.bc i hi_bdry (m + 1)]
      exact hq i hi_bdry (m + 1) hn

/-- Dynamic discrete maximum principle (supremum form) for `IsDiscreteQNLSolutionSec4`. -/
theorem discreteQNLOpSec4_dynamic_dmp_sup {N r N_T : ℕ} {T : ℝ} (hr : 1 ≤ r) (hrN : r ≤ N)
    (h2r : 2 * r ≤ N + 2) (hT : 0 < T) (hNT : 1 ≤ N_T) (hcfl : Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u f : ℤ → ℕ → ℝ} {g : ℤ → ℝ} {q : ℤ → ℕ → ℝ}
    (hu : IsDiscreteQNLSolutionSec4 N r N_T T (rescaledKernel (horizon N r) γ) u f g q)
    (hf : ∀ i ∈ interiorIdx N, ∀ n < N_T, f i n ≤ 0) :
    ∀ n ≤ N_T, ∀ i ∈ totalIdx N r,
      u i n ≤ max ((totalIdx N r).sup' (nonempty_totalIdx N r) g)
        ((bdryIdx N r ×ˢ Finset.range (N_T + 1)).sup'
          ((nonempty_bdryIdx N r).product ⟨0, Finset.mem_range.mpr (Nat.succ_pos N_T)⟩)
          (fun p ↦ q p.1 p.2)) := by
  refine discreteQNLOpSec4_dynamic_dmp hr hrN h2r hT hNT hcfl hγ hu hf ?_ ?_
  · intro i hi; exact le_max_of_le_left (Finset.le_sup' g hi)
  · intro i hi n hn
    let p : ℤ × ℕ := (i, n)
    change q p.1 p.2 ≤ _
    exact le_max_of_le_right
      (Finset.le_sup' (fun p : ℤ × ℕ ↦ q p.1 p.2)
        (Finset.mem_product.mpr ⟨hi, Finset.mem_range.mpr (Nat.lt_add_one_iff.mpr hn)⟩))

end DynamicDMP

/-! ### 4. Stability Bound for Inhomogeneous Forcing (`\eqref{DMP_10}`) -/

section StabilityCorollary

private lemma comparison_sol_discreteQNLOp {N r N_T : ℕ} {T : ℝ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    {γ_δ : ℝ → ℝ} {u f : ℤ → ℕ → ℝ} {g : ℤ → ℝ} {q : ℤ → ℕ → ℝ}
    (hu : IsDiscreteQNLSolution N r N_T T γ_δ u f g q) (F_bound : ℝ) :
    IsDiscreteQNLSolution N r N_T T γ_δ
      (fun i n ↦ u i n + (T - timePt T N_T n) * F_bound)
      (fun i n ↦ f i n - F_bound)
      (fun i ↦ g i + T * F_bound)
      (fun i n ↦ q i n + (T - timePt T N_T n) * F_bound) where
  step i hi n hn := by
    have hdt0 : Δt T N_T ≠ 0 := Δt_ne_zero hT hNT
    have hL : discreteQNLOp N r γ_δ (fun k ↦ u k n + (T - timePt T N_T n) * F_bound) i =
        discreteQNLOp N r γ_δ (fun k ↦ u k n) i :=
      discreteQNLOp_add_const N r γ_δ (fun k ↦ u k n) ((T - timePt T N_T n) * F_bound) i
    have hdiff : ((u i (n + 1) + (T - timePt T N_T (n + 1)) * F_bound) -
          (u i n + (T - timePt T N_T n) * F_bound)) / Δt T N_T =
        (u i (n + 1) - u i n) / Δt T N_T - F_bound := by
      simp only [timePt_apply]
      push_cast
      field_simp [hdt0]; ring
    rw [hdiff, hL, hu.step i hi n hn]
    ring
  ic i hi := by simp [hu.ic i hi]
  bc i hi n := by simp [hu.bc i hi n]

private lemma comparison_sol_discreteQNLOpSec4 {N r N_T : ℕ} {T : ℝ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    {γ_δ : ℝ → ℝ} {u f : ℤ → ℕ → ℝ} {g : ℤ → ℝ} {q : ℤ → ℕ → ℝ}
    (hu : IsDiscreteQNLSolutionSec4 N r N_T T γ_δ u f g q) (F_bound : ℝ) :
    IsDiscreteQNLSolutionSec4 N r N_T T γ_δ
      (fun i n ↦ u i n + (T - timePt T N_T n) * F_bound)
      (fun i n ↦ f i n - F_bound)
      (fun i ↦ g i + T * F_bound)
      (fun i n ↦ q i n + (T - timePt T N_T n) * F_bound) where
  step i hi n hn := by
    have hdt0 : Δt T N_T ≠ 0 := Δt_ne_zero hT hNT
    have hL : discreteQNLOpSec4 N r γ_δ (fun k ↦ u k n + (T - timePt T N_T n) * F_bound) i =
        discreteQNLOpSec4 N r γ_δ (fun k ↦ u k n) i :=
      discreteQNLOpSec4_add_const N r γ_δ (fun k ↦ u k n) ((T - timePt T N_T n) * F_bound) i
    have hdiff : ((u i (n + 1) + (T - timePt T N_T (n + 1)) * F_bound) -
          (u i n + (T - timePt T N_T n) * F_bound)) / Δt T N_T =
        (u i (n + 1) - u i n) / Δt T N_T - F_bound := by
      simp only [timePt_apply]
      push_cast
      field_simp [hdt0]; ring
    rw [hdiff, hL, hu.step i hi n hn]
    ring
  ic i hi := by simp [hu.ic i hi]
  bc i hi n := by simp [hu.bc i hi n]

private lemma timePt_le_T {T : ℝ} (hT : 0 < T) {N_T n : ℕ} (hNT : 1 ≤ N_T) (hn : n ≤ N_T) :
    timePt T N_T n ≤ T := by
  rw [timePt_apply, Δt_def]
  have hNT_pos : (0 : ℝ) < (N_T : ℝ) := by exact_mod_cast hNT
  have hn_le : (n : ℝ) ≤ (N_T : ℝ) := by exact_mod_cast hn
  calc
    (n : ℝ) * (T / (N_T : ℝ)) = ((n : ℝ) / (N_T : ℝ)) * T := by ring
    _ ≤ 1 * T := mul_le_mul_of_nonneg_right ((div_le_one hNT_pos).mpr hn_le) hT.le
    _ = T := one_mul T

/-- Upper `l^∞` stability bound for `IsDiscreteQNLSolution`:
if `f i m ≤ F_bound` for `i ∈ I_Ω, m < N_T`, `g i ≤ B_bound` on `I`, and `q i n ≤ B_bound`
on `I_B × {0, ..., N_T}`, then `u i n ≤ T * F_bound + B_bound` for all `n ≤ N_T`, `i ∈ I`. -/
theorem discreteQNLOp_stability_upper {N r N_T : ℕ} {T : ℝ} (hr : 1 ≤ r) (hrN : r ≤ N)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hcfl : Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u f : ℤ → ℕ → ℝ} {g : ℤ → ℝ} {q : ℤ → ℕ → ℝ}
    (hu : IsDiscreteQNLSolution N r N_T T (rescaledKernel (horizon N r) γ) u f g q)
    {F_bound B_bound : ℝ} (hF_nn : 0 ≤ F_bound)
    (hf : ∀ i ∈ interiorIdx N, ∀ n < N_T, f i n ≤ F_bound)
    (hg : ∀ i ∈ totalIdx N r, g i ≤ B_bound) (hq : ∀ i ∈ bdryIdx N r, ∀ n ≤ N_T, q i n ≤ B_bound) :
    ∀ n ≤ N_T, ∀ i ∈ totalIdx N r, u i n ≤ T * F_bound + B_bound := by
  have hw := comparison_sol_discreteQNLOp hT hNT hu F_bound
  have hdmp := discreteQNLOp_dynamic_dmp hr hrN hT hNT hcfl hγ hw
    (fun i hi n hn ↦ by linarith [hf i hi n hn])
    (M := T * F_bound + B_bound)
    (fun i hi ↦ by linarith [hg i hi])
    (fun i hi n hn ↦ by
      have h0 : 0 ≤ timePt T N_T n := mul_nonneg (Nat.cast_nonneg n) (Δt_nonneg hT.le N_T)
      nlinarith [hq i hi n hn])
  intro n hn i hi
  have htn : timePt T N_T n ≤ T := timePt_le_T hT hNT hn
  have hnonneg : 0 ≤ (T - timePt T N_T n) * F_bound := mul_nonneg (sub_nonneg.mpr htn) hF_nn
  linarith [hdmp n hn i hi]

/-- **Two-sided $\ell^\infty$ Stability Bound** for `IsDiscreteQNLSolution`:
`|u i n| ≤ T * F_bound + B_bound` for all `n ≤ N_T`, `i ∈ I`. -/
theorem discreteQNLOp_stability_abs {N r N_T : ℕ} {T : ℝ} (hr : 1 ≤ r) (hrN : r ≤ N)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hcfl : Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u f : ℤ → ℕ → ℝ} {g : ℤ → ℝ} {q : ℤ → ℕ → ℝ}
    (hu : IsDiscreteQNLSolution N r N_T T (rescaledKernel (horizon N r) γ) u f g q)
    {F_bound B_bound : ℝ} (hF_nn : 0 ≤ F_bound)
    (hf : ∀ i ∈ interiorIdx N, ∀ n < N_T, |f i n| ≤ F_bound)
    (hg : ∀ i ∈ totalIdx N r, |g i| ≤ B_bound)
    (hq : ∀ i ∈ bdryIdx N r, ∀ n ≤ N_T, |q i n| ≤ B_bound) :
    ∀ n ≤ N_T, ∀ i ∈ totalIdx N r, |u i n| ≤ T * F_bound + B_bound := by
  have hpos := discreteQNLOp_stability_upper hr hrN hT hNT hcfl hγ hu hF_nn
    (fun i hi n hn ↦ (le_abs_self _).trans (hf i hi n hn))
    (fun i hi ↦ (le_abs_self _).trans (hg i hi))
    (fun i hi n hn ↦ (le_abs_self _).trans (hq i hi n hn))
  have hneg := discreteQNLOp_stability_upper hr hrN hT hNT hcfl hγ
    (isDiscreteQNLSolution_neg hu) hF_nn
    (fun i hi n hn ↦ by simpa using (neg_le_abs _).trans (hf i hi n hn))
    (fun i hi ↦ by simpa using (neg_le_abs _).trans (hg i hi))
    (fun i hi n hn ↦ by simpa using (neg_le_abs _).trans (hq i hi n hn))
  intro n hn i hi
  have h1 : (-u) i n = -u i n := rfl
  exact abs_le.mpr ⟨by linarith [hneg n hn i hi, h1], hpos n hn i hi⟩

/-- Upper `l^∞` stability bound for `IsDiscreteQNLSolutionSec4`. -/
theorem discreteQNLOpSec4_stability_upper {N r N_T : ℕ} {T : ℝ} (hr : 1 ≤ r) (hrN : r ≤ N)
    (h2r : 2 * r ≤ N + 2) (hT : 0 < T) (hNT : 1 ≤ N_T) (hcfl : Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u f : ℤ → ℕ → ℝ} {g : ℤ → ℝ} {q : ℤ → ℕ → ℝ}
    (hu : IsDiscreteQNLSolutionSec4 N r N_T T (rescaledKernel (horizon N r) γ) u f g q)
    {F_bound B_bound : ℝ} (hF_nn : 0 ≤ F_bound)
    (hf : ∀ i ∈ interiorIdx N, ∀ n < N_T, f i n ≤ F_bound)
    (hg : ∀ i ∈ totalIdx N r, g i ≤ B_bound) (hq : ∀ i ∈ bdryIdx N r, ∀ n ≤ N_T, q i n ≤ B_bound) :
    ∀ n ≤ N_T, ∀ i ∈ totalIdx N r, u i n ≤ T * F_bound + B_bound := by
  have hw := comparison_sol_discreteQNLOpSec4 hT hNT hu F_bound
  have hdmp := discreteQNLOpSec4_dynamic_dmp hr hrN h2r hT hNT hcfl hγ hw
    (fun i hi n hn ↦ by linarith [hf i hi n hn])
    (M := T * F_bound + B_bound)
    (fun i hi ↦ by linarith [hg i hi])
    (fun i hi n hn ↦ by
      have h0 : 0 ≤ timePt T N_T n := mul_nonneg (Nat.cast_nonneg n) (Δt_nonneg hT.le N_T)
      nlinarith [hq i hi n hn])
  intro n hn i hi
  have htn : timePt T N_T n ≤ T := timePt_le_T hT hNT hn
  have hnonneg : 0 ≤ (T - timePt T N_T n) * F_bound := mul_nonneg (sub_nonneg.mpr htn) hF_nn
  linarith [hdmp n hn i hi]

/-- **Two-sided $\ell^\infty$ Stability Bound** for `IsDiscreteQNLSolutionSec4`. -/
theorem discreteQNLOpSec4_stability_abs {N r N_T : ℕ} {T : ℝ} (hr : 1 ≤ r) (hrN : r ≤ N)
    (h2r : 2 * r ≤ N + 2) (hT : 0 < T) (hNT : 1 ≤ N_T) (hcfl : Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u f : ℤ → ℕ → ℝ} {g : ℤ → ℝ} {q : ℤ → ℕ → ℝ}
    (hu : IsDiscreteQNLSolutionSec4 N r N_T T (rescaledKernel (horizon N r) γ) u f g q)
    {F_bound B_bound : ℝ} (hF_nn : 0 ≤ F_bound)
    (hf : ∀ i ∈ interiorIdx N, ∀ n < N_T, |f i n| ≤ F_bound)
    (hg : ∀ i ∈ totalIdx N r, |g i| ≤ B_bound)
    (hq : ∀ i ∈ bdryIdx N r, ∀ n ≤ N_T, |q i n| ≤ B_bound) :
    ∀ n ≤ N_T, ∀ i ∈ totalIdx N r, |u i n| ≤ T * F_bound + B_bound := by
  have hpos := discreteQNLOpSec4_stability_upper hr hrN h2r hT hNT hcfl hγ hu hF_nn
    (fun i hi n hn ↦ (le_abs_self _).trans (hf i hi n hn))
    (fun i hi ↦ (le_abs_self _).trans (hg i hi))
    (fun i hi n hn ↦ (le_abs_self _).trans (hq i hi n hn))
  have hneg := discreteQNLOpSec4_stability_upper hr hrN h2r hT hNT hcfl hγ
    (isDiscreteQNLSolutionSec4_neg hu) hF_nn
    (fun i hi n hn ↦ by simpa using (neg_le_abs _).trans (hf i hi n hn))
    (fun i hi ↦ by simpa using (neg_le_abs _).trans (hg i hi))
    (fun i hi n hn ↦ by simpa using (neg_le_abs _).trans (hq i hi n hn))
  intro n hn i hi
  have h1 : (-u) i n = -u i n := rfl
  exact abs_le.mpr ⟨by linarith [hneg n hn i hi, h1], hpos n hn i hi⟩

end StabilityCorollary

end Papers.arxiv_2105_00601

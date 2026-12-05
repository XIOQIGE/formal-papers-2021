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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2105_00601.ExamplesAndCounterexamples

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order-of-Accuracy Counterexamples (`O(Δx^2)` vs `O(Δx)`)

Formal counterexamples on the `C^3` compactly supported stationary solution `chiBump` (which
satisfies both `IsQNLSolution` and interface alignment at `x = 0`) refuting the second-order
spatial and global `O(Δx^2)` estimates for Amanda Gute and Xingjie Helen Li,
*Maximum Principle Preserving Finite Difference Scheme for 1-D Nonlocal-to-Local Diffusion
Problems* (`arXiv:2105.00601`, 2021-05-02 snapshot):

- `erratum_nonlocal_o_dx2_failure`: `\eqref{NLerror}` (line 365) claims `O(Δt) · O(Δx)^2 +
  O(Δt^2)` single-step truncation error in the nonlocal region, whereas on `chiBump` at `x = -1/2`
  (with `δ = 1/16`, `Δt = Δx^2 / 4`) the single-step error is bounded below by `(1/80) Δt Δx`,
  exceeding `C Δt (Δx^2 + Δt)` for every constant `C > 0`.
- `erratum_global_o_dx2_failure`: `\eqref{Conv}` (line 717) claims `|u(x_i, t^n) - u_i^n| ≤
  T · C_δ (Δx^2 + Δt)`, whereas testing the discrete error equation against a smooth compactly
  supported test function in `[-9/16, -7/16]` yields `|u - u_disc|_{∞} = Ω(Δx)`, exceeding
  `T C (Δx^2 + Δt)` for every constant `C > 0`.

## Main declarations

- `Papers.arxiv_2105_00601.erratum_nonlocal_o_dx2_failure`,
  `Papers.arxiv_2105_00601.erratum_global_o_dx2_failure`.

## Source correspondence

- Section 3 (`\eqref{NLerror}`, lines 350–366): `erratum_nonlocal_o_dx2_failure`.
- Section 5 (`\eqref{Conv}`, lines 714–720): `erratum_global_o_dx2_failure`.

## Formalization Notes

- Each declaration in this module witnesses an `O(Δx^2)` claim listed in
  `README.md#formalization-notes` on the
  genuine `C^3` solution `chiBump` satisfying all standing and interface hypotheses.
-/

@[expose] public section

namespace Papers.arxiv_2105_00601

open MeasureTheory Set
open scoped Interval

/-! ### 1. Exact Nonlocal Lower Bound on `chiBump` -/

section NonlocalOrderFailure

private lemma chiBump_eq_quarter_sub_sq {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 0) :
    chiBump y = (1 / 4 - (y + 1 / 2) ^ 2) ^ 4 := by
  rw [chiBump_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
  ring

private lemma chi_poly_second_diff_sub {u b s : ℝ} (hb : b ≠ 0) (hs : s ≠ 0) :
    ((1 / 4 - (u + b) ^ 2) ^ 4 - 2 * (1 / 4 - u ^ 2) ^ 4 + (1 / 4 - (u - b) ^ 2) ^ 4) / b ^ 2 -
      ((1 / 4 - (u + s) ^ 2) ^ 4 - 2 * (1 / 4 - u ^ 2) ^ 4 + (1 / 4 - (u - s) ^ 2) ^ 4) / s ^ 2 =
      (b ^ 2 - s ^ 2) *
        (3 / 4 - 30 * u ^ 2 + 140 * u ^ 4 - 2 * (b ^ 2 + s ^ 2) +
          56 * u ^ 2 * (b ^ 2 + s ^ 2) + 2 * (b ^ 4 + b ^ 2 * s ^ 2 + s ^ 4)) := by
  field_simp [hb, hs]
  ring

private lemma chiBump_second_diff_sub_ge {x b s : ℝ} (hx : x ∈ Icc (-9 / 16 : ℝ) (-7 / 16))
    (hs0 : 0 < s) (hsb : s ≤ b) (hb : b ≤ 1 / 16) :
    (1 / 2 : ℝ) * (b ^ 2 - s ^ 2) ≤
      (chiBump (x + b) - 2 * chiBump x + chiBump (x - b)) / b ^ 2 -
        (chiBump (x + s) - 2 * chiBump x + chiBump (x - s)) / s ^ 2 := by
  have hx_mem : x ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hxb_p : x + b ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hx.1, hs0, hsb], by linarith [hx.2, hb]⟩
  have hxb_m : x - b ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hx.1, hb], by linarith [hx.2, hs0, hsb]⟩
  have hxs_p : x + s ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hx.1, hs0], by linarith [hx.2, hsb, hb]⟩
  have hxs_m : x - s ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hx.1, hsb, hb], by linarith [hx.2, hs0]⟩
  rw [chiBump_eq_quarter_sub_sq hxb_p, chiBump_eq_quarter_sub_sq hx_mem,
    chiBump_eq_quarter_sub_sq hxb_m, chiBump_eq_quarter_sub_sq hxs_p,
    chiBump_eq_quarter_sub_sq hxs_m]
  have heq_add : ∀ t : ℝ, (x + t + 1 / 2) = (x + 1 / 2) + t := fun t ↦ by ring
  have heq_sub : ∀ t : ℝ, (x - t + 1 / 2) = (x + 1 / 2) - t := fun t ↦ by ring
  rw [heq_add b, heq_sub b, heq_add s, heq_sub s]
  have hb_pos : 0 < b := lt_of_lt_of_le hs0 hsb
  rw [chi_poly_second_diff_sub hb_pos.ne' hs0.ne']
  let u : ℝ := x + 1 / 2
  have hu_lo : -1 / 16 ≤ u := by dsimp only [u]; linarith [hx.1]
  have hu_hi : u ≤ 1 / 16 := by dsimp only [u]; linarith [hx.2]
  have hu2 : u ^ 2 ≤ 1 / 256 := by nlinarith
  have hs2 : s ^ 2 ≤ 1 / 256 := by nlinarith [hs0, hsb, hb]
  have hb2 : b ^ 2 ≤ 1 / 256 := by nlinarith [hb_pos, hb]
  have hdiff_nn : 0 ≤ b ^ 2 - s ^ 2 := by nlinarith [hs0, hsb]
  have hbrack : (1 / 2 : ℝ) ≤
      3 / 4 - 30 * u ^ 2 + 140 * u ^ 4 - 2 * (b ^ 2 + s ^ 2) +
        56 * u ^ 2 * (b ^ 2 + s ^ 2) + 2 * (b ^ 4 + b ^ 2 * s ^ 2 + s ^ 4) := by
    have h1 : 0 ≤ 140 * u ^ 4 := by positivity
    have h2 : 0 ≤ 56 * u ^ 2 * (b ^ 2 + s ^ 2) := by positivity
    have h3 : 0 ≤ 2 * (b ^ 4 + b ^ 2 * s ^ 2 + s ^ 4) := by positivity
    linarith
  have hres := mul_le_mul_of_nonneg_left hbrack hdiff_nn
  dsimp only [u] at hres
  calc
    (1 / 2 : ℝ) * (b ^ 2 - s ^ 2) = (b ^ 2 - s ^ 2) * (1 / 2) := by ring
    _ ≤ _ := hres

private lemma poly_quartic_subinterval_integral {dx : ℝ} {j : ℕ} (hj : 1 ≤ j) :
    ∫ s in (((j - 1 : ℕ) : ℝ) * dx)..((j : ℝ) * dx),
        (((j : ℝ) * dx) ^ 2 - s ^ 2) * s ^ 2 =
      (dx ^ 5 / 15) * (15 * (j : ℝ) ^ 3 - 25 * (j : ℝ) ^ 2 + 15 * (j : ℝ) - 3) := by
  let a : ℝ := ((j - 1 : ℕ) : ℝ) * dx
  let b : ℝ := (j : ℝ) * dx
  have hanti : ∀ s : ℝ,
      HasDerivAt (fun t ↦ b ^ 2 * (t ^ 3 / 3) - t ^ 5 / 5) ((b ^ 2 - s ^ 2) * s ^ 2) s := by
    intro s
    have h1 : HasDerivAt (fun t ↦ b ^ 2 * (t ^ 3 / 3)) (b ^ 2 * s ^ 2) s := by
      have hp := (hasDerivAt_pow 3 s).div_const (3 : ℝ)
      simpa using (hp.const_mul (b ^ 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t ↦ t ^ 5 / 5) (s ^ 4) s := by
      simpa using ((hasDerivAt_pow 5 s).div_const (5 : ℝ)).congr_deriv (by ring)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hanti s)
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  dsimp only [a, b]
  rw [Nat.cast_sub hj, Nat.cast_one]
  ring

private lemma quartic_excess_ge (j : ℕ) (hj : 1 ≤ j) :
    2 * ((j : ℝ) ^ 4 - ((j - 1 : ℕ) : ℝ) ^ 4) ≤
      15 * (j : ℝ) ^ 3 - 25 * (j : ℝ) ^ 2 + 15 * (j : ℝ) - 3 := by
  rw [Nat.cast_sub hj, Nat.cast_one]
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : 0 ≤ (j : ℝ) - 1 := by linarith
  have h2 : 0 ≤ 7 * (j : ℝ) ^ 2 - 6 * (j : ℝ) + 1 := by nlinarith
  have hdiff : 15 * (j : ℝ) ^ 3 - 25 * (j : ℝ) ^ 2 + 15 * (j : ℝ) - 3 -
      2 * ((j : ℝ) ^ 4 - ((j : ℝ) - 1) ^ 4) =
      ((j : ℝ) - 1) * (7 * (j : ℝ) ^ 2 - 6 * (j : ℝ) + 1) := by ring
  linarith [mul_nonneg h1 h2]

private lemma nonlocalOp_chiBump_subinterval_eq {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    let δ : ℝ := 1 / 16
    let N : ℕ := 16 * k
    let r : ℕ := k
    let γ_δ := rescaledKernel δ constKernelProfile
    nonlocalOp δ γ_δ chiBump x =
      ∑ j ∈ Finset.Icc 1 r,
        ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
          ((chiBump (x + s) - 2 * chiBump x + chiBump (x - s)) / s ^ 2) * (s ^ 2 * γ_δ s) := by
  dsimp only
  let δ : ℝ := 1 / 16
  let N : ℕ := 16 * k
  let r : ℕ := k
  let γ_δ := rescaledKernel δ constKernelProfile
  have hN : 1 ≤ N := by omega
  have hdx : 0 < Δx N := Δx_pos hN
  have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hhor : horizon N r = δ := by
    rw [horizon_def, Δx_def]; dsimp only [N, r, δ]; push_cast; field_simp [hk0]
  have hker : ∀ s ∈ Icc (-δ) δ, γ_δ s = 3 / δ ^ 3 := fun s hs ↦ by
    dsimp only [γ_δ]
    rw [rescaledKernel_constKernelProfile_eq (by norm_num [δ]),
      ite_eq_left_iff.mpr fun h ↦ absurd hs h]
  have hcont : ContinuousOn (fun s ↦ (chiBump (x + s) - chiBump x) * γ_δ s) (uIcc (-δ) δ) := by
    rw [uIcc_of_le (by norm_num [δ])]
    have hc : ContinuousOn (fun s ↦ (chiBump (x + s) - chiBump x) * (3 / δ ^ 3)) (Icc (-δ) δ) :=
      ((contDiff_chiBump.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).mul continuous_const |>.continuousOn
    exact hc.congr fun s hs ↦ by rw [hker s hs]
  have hsplit : nonlocalOp δ γ_δ chiBump x =
      ∫ s in (0 : ℝ)..δ, (chiBump (x + s) - 2 * chiBump x + chiBump (x - s)) * γ_δ s := by
    rw [nonlocalOp_def]; dsimp only
    have h1 : IntervalIntegrable (fun s ↦ (chiBump (x + s) - chiBump x) * γ_δ s) volume (-δ) 0 :=
      hcont.intervalIntegrable.mono_set (by
        rw [uIcc_of_le (by norm_num [δ]), uIcc_of_le (by norm_num [δ])]
        exact Icc_subset_Icc le_rfl (by norm_num [δ]))
    have h2 : IntervalIntegrable (fun s ↦ (chiBump (x + s) - chiBump x) * γ_δ s) volume 0 δ :=
      hcont.intervalIntegrable.mono_set (by
        rw [uIcc_of_le (by norm_num [δ]), uIcc_of_le (by norm_num [δ])]
        exact Icc_subset_Icc (by norm_num [δ]) le_rfl)
    have hneg : ∫ s in (-δ)..0, (chiBump (x + s) - chiBump x) * γ_δ s =
        ∫ s in (0 : ℝ)..δ, (chiBump (x - s) - chiBump x) * γ_δ s := by
      have hcomp := intervalIntegral.integral_comp_neg (a := -δ) (b := 0)
        (f := fun s ↦ (chiBump (x - s) - chiBump x) * γ_δ s)
      simp only [neg_zero, neg_neg] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [γ_δ]; rw [rescaledKernel_neg, sub_neg_eq_add]
    have hint_m : IntervalIntegrable (fun s ↦ (chiBump (x - s) - chiBump x) * γ_δ s)
        volume 0 δ := by
      have hc : ContinuousOn (fun s ↦ (chiBump (x - s) - chiBump x) * (3 / δ ^ 3)) (uIcc 0 δ) :=
        ((contDiff_chiBump.continuous.comp (continuous_const.sub continuous_id)).sub
          continuous_const).mul continuous_const |>.continuousOn
      refine hc.intervalIntegrable.congr fun s hs ↦ ?_
      rw [uIoc_of_le (by norm_num [δ])] at hs
      rw [hker s ⟨by dsimp only [δ]; linarith [hs.1], hs.2⟩]
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hneg,
      ← intervalIntegral.integral_add hint_m h2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_; ring
  rw [hsplit]
  have hint_main : IntervalIntegrable
      (fun s ↦ ((chiBump (x + s) - 2 * chiBump x + chiBump (x - s)) / s ^ 2) *
        (s ^ 2 * γ_δ s)) volume 0 δ := by
    have hcc : ContinuousOn
        (fun s ↦ (chiBump (x + s) - 2 * chiBump x + chiBump (x - s)) * (3 / δ ^ 3)) (uIcc 0 δ) :=
      (((contDiff_chiBump.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).add
        (contDiff_chiBump.continuous.comp (continuous_const.sub continuous_id))).mul
        continuous_const |>.continuousOn
    refine hcc.intervalIntegrable.congr fun s hs ↦ ?_
    rw [uIoc_of_le (by norm_num [δ])] at hs
    rw [hker s ⟨by dsimp only [δ]; linarith [hs.1], hs.2⟩]
    field_simp [hs.1.ne']
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico (Nat.zero_le r)
    (a := fun m ↦ (m : ℝ) * Δx N) fun m hm ↦ by
    refine hint_main.mono_set ?_
    rw [uIcc_of_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hdx.le),
      uIcc_of_le (by norm_num [δ])]
    have hm_le : ((m + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.succ_le_of_lt hm.2
    have hmr : (((m + 1 : ℕ) : ℝ) * Δx N) ≤ δ :=
      (mul_le_mul_of_nonneg_right hm_le hdx.le).trans_eq (by rw [← horizon_def, hhor])
    exact Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg m) hdx.le) hmr
  simp only [Nat.cast_zero, zero_mul] at hsum
  rw [show (r : ℝ) * Δx N = δ by rw [← horizon_def, hhor] ] at hsum
  have hpart :
      ∑ m ∈ Finset.Ico 0 r,
          ∫ s in ((m : ℝ) * Δx N)..(((m + 1 : ℕ) : ℝ) * Δx N),
            ((chiBump (x + s) - 2 * chiBump x + chiBump (x - s)) / s ^ 2) * (s ^ 2 * γ_δ s) =
        ∫ s in (0 : ℝ)..δ, (chiBump (x + s) - 2 * chiBump x + chiBump (x - s)) * γ_δ s := by
    rw [hsum]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le (by norm_num [δ])] at hs
    field_simp [hs.1.ne']
  rw [← hpart]
  refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Ico] at hm; simp only [Finset.mem_Icc]; omega
  · intro _ _ _ _ h; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
  · intro m _; dsimp only [N, δ, γ_δ]; simp only [Nat.add_sub_cancel]

private lemma chiBump_subinterval_truncation_ge {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Icc (-9 / 16 : ℝ) (-7 / 16)) {j : ℕ} (hj : j ∈ Finset.Icc 1 k) :
    let δ : ℝ := 1 / 16
    let N : ℕ := 16 * k
    let γ_δ := rescaledKernel δ constKernelProfile
    (3 / (2 * δ ^ 3)) * ((Δx N) ^ 5 / 15) * (2 * ((j : ℝ) ^ 4 - ((j - 1 : ℕ) : ℝ) ^ 4)) ≤
      (∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
          ((chiBump (x + (j : ℝ) * Δx N) - 2 * chiBump x + chiBump (x - (j : ℝ) * Δx N)) /
            ((j : ℝ) * Δx N) ^ 2) * (s ^ 2 * γ_δ s)) -
        ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
          ((chiBump (x + s) - 2 * chiBump x + chiBump (x - s)) / s ^ 2) * (s ^ 2 * γ_δ s) := by
  dsimp only
  let δ : ℝ := 1 / 16
  let N : ℕ := 16 * k
  let γ_δ := rescaledKernel δ constKernelProfile
  have hN : 1 ≤ N := by omega
  have hdx : 0 < Δx N := Δx_pos hN
  have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hhor : horizon N k = δ := by
    rw [horizon_def, Δx_def]; dsimp only [N, δ]; push_cast; field_simp [hk0]
  have hker : ∀ s ∈ Icc (-δ) δ, γ_δ s = 3 / δ ^ 3 := fun s hs ↦ by
    dsimp only [γ_δ]
    rw [rescaledKernel_constKernelProfile_eq (by norm_num [δ]),
      ite_eq_left_iff.mpr fun h ↦ absurd hs h]
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  have ha_le : (((j - 1 : ℕ) : ℝ) * Δx N) ≤ (j : ℝ) * Δx N :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1) hdx.le
  have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hjb : (j : ℝ) * Δx N ≤ δ :=
    (mul_le_mul_of_nonneg_right hjk' hdx.le).trans_eq (by rw [← horizon_def, hhor])
  have ha0 : 0 ≤ (((j - 1 : ℕ) : ℝ) * Δx N) := mul_nonneg (Nat.cast_nonneg _) hdx.le
  have hint1 : IntervalIntegrable
      (fun s ↦ ((chiBump (x + (j : ℝ) * Δx N) - 2 * chiBump x +
          chiBump (x - (j : ℝ) * Δx N)) / ((j : ℝ) * Δx N) ^ 2) * (s ^ 2 * γ_δ s))
      volume (((j - 1 : ℕ) : ℝ) * Δx N) ((j : ℝ) * Δx N) :=
    (intervalIntegrable_sq_mul_rescaledKernel isQNLProfile_constKernelProfile (by norm_num [δ])
      ha0 ha_le hjb).const_mul _
  have hint2 : IntervalIntegrable
      (fun s ↦ ((chiBump (x + s) - 2 * chiBump x + chiBump (x - s)) / s ^ 2) * (s ^ 2 * γ_δ s))
      volume (((j - 1 : ℕ) : ℝ) * Δx N) ((j : ℝ) * Δx N) := by
    have hcc : ContinuousOn
        (fun s ↦ (chiBump (x + s) - 2 * chiBump x + chiBump (x - s)) * (3 / δ ^ 3))
        (uIcc (((j - 1 : ℕ) : ℝ) * Δx N) ((j : ℝ) * Δx N)) :=
      (((contDiff_chiBump.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).add
        (contDiff_chiBump.continuous.comp (continuous_const.sub continuous_id))).mul
        continuous_const |>.continuousOn
    refine hcc.intervalIntegrable.congr fun s hs ↦ ?_
    rw [uIoc_of_le ha_le] at hs
    have hs_pos : 0 < s := lt_of_le_of_lt ha0 hs.1
    rw [hker s ⟨by dsimp only [δ]; linarith, hs.2.trans hjb⟩]
    field_simp [pow_ne_zero 2 hs_pos.ne']
  have hint_lo : IntervalIntegrable
      (fun s ↦ (3 / (2 * δ ^ 3)) * (((j : ℝ) * Δx N) ^ 2 - s ^ 2) * s ^ 2)
      volume (((j - 1 : ℕ) : ℝ) * Δx N) ((j : ℝ) * Δx N) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hmono :
      ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
          (3 / (2 * δ ^ 3)) * (((j : ℝ) * Δx N) ^ 2 - s ^ 2) * s ^ 2 ≤
        ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
          (((chiBump (x + (j : ℝ) * Δx N) - 2 * chiBump x +
              chiBump (x - (j : ℝ) * Δx N)) / ((j : ℝ) * Δx N) ^ 2) * (s ^ 2 * γ_δ s) -
            ((chiBump (x + s) - 2 * chiBump x + chiBump (x - s)) / s ^ 2) * (s ^ 2 * γ_δ s)) := by
    refine intervalIntegral.integral_mono_on ha_le hint_lo (hint1.sub hint2) fun s hs ↦ ?_
    rcases eq_or_lt_of_le (ha0.trans hs.1) with rfl | hs_pos
    · simp
    · have hmem : s ∈ Icc (-δ) δ := ⟨by dsimp only [δ]; linarith, hs.2.trans hjb⟩
      have hsd := chiBump_second_diff_sub_ge hx hs_pos hs.2 hjb
      have hfac :
          ((chiBump (x + (j : ℝ) * Δx N) - 2 * chiBump x +
              chiBump (x - (j : ℝ) * Δx N)) / ((j : ℝ) * Δx N) ^ 2) * (s ^ 2 * γ_δ s) -
            ((chiBump (x + s) - 2 * chiBump x + chiBump (x - s)) / s ^ 2) * (s ^ 2 * γ_δ s) =
          ((chiBump (x + (j : ℝ) * Δx N) - 2 * chiBump x +
              chiBump (x - (j : ℝ) * Δx N)) / ((j : ℝ) * Δx N) ^ 2 -
            (chiBump (x + s) - 2 * chiBump x + chiBump (x - s)) / s ^ 2) *
              (s ^ 2 * (3 / δ ^ 3)) := by rw [hker s hmem]; ring
      rw [hfac]
      have hnn : 0 ≤ s ^ 2 * (3 / δ ^ 3) := by positivity [δ]
      calc
        (3 / (2 * δ ^ 3)) * (((j : ℝ) * Δx N) ^ 2 - s ^ 2) * s ^ 2
          = ((1 / 2 : ℝ) * (((j : ℝ) * Δx N) ^ 2 - s ^ 2)) * (s ^ 2 * (3 / δ ^ 3)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsd hnn
  have heval_lo :
      ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
          (3 / (2 * δ ^ 3)) * (((j : ℝ) * Δx N) ^ 2 - s ^ 2) * s ^ 2 =
        (3 / (2 * δ ^ 3)) * ((Δx N ^ 5 / 15) *
          (15 * (j : ℝ) ^ 3 - 25 * (j : ℝ) ^ 2 + 15 * (j : ℝ) - 3)) := by
    have hp : (fun s ↦ (3 / (2 * δ ^ 3)) * (((j : ℝ) * Δx N) ^ 2 - s ^ 2) * s ^ 2) =
        fun s ↦ (3 / (2 * δ ^ 3)) * ((((j : ℝ) * Δx N) ^ 2 - s ^ 2) * s ^ 2) := by ext s; ring
    rw [hp, intervalIntegral.integral_const_mul, poly_quartic_subinterval_integral hj1]
  have hq_le :
      (3 / (2 * δ ^ 3)) * ((Δx N) ^ 5 / 15) * (2 * ((j : ℝ) ^ 4 - ((j - 1 : ℕ) : ℝ) ^ 4)) ≤
        (3 / (2 * δ ^ 3)) * ((Δx N ^ 5 / 15) *
          (15 * (j : ℝ) ^ 3 - 25 * (j : ℝ) ^ 2 + 15 * (j : ℝ) - 3)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (quartic_excess_ge j hj1) (by positivity)) (by norm_num [δ])
  exact hq_le.trans (heval_lo ▸ hmono)

private lemma nonlocal_chiBump_truncation_lower {k : ℕ} (hk : 1 ≤ k) {i : ℤ}
    (hgrid_mem : gridPt (16 * k) i ∈ Icc (-9 / 16 : ℝ) (-7 / 16)) :
    let δ : ℝ := 1 / 16
    let N : ℕ := 16 * k
    let r : ℕ := k
    let γ_δ := rescaledKernel δ constKernelProfile
    (1 / 80 : ℝ) * Δx N ≤
      discreteQNLOp N r γ_δ (fun m ↦ chiBump (gridPt N m)) i -
        nonlocalOp δ γ_δ chiBump (gridPt N i) := by
  dsimp only
  let δ : ℝ := 1 / 16
  let N : ℕ := 16 * k
  let r : ℕ := k
  let γ_δ := rescaledKernel δ constKernelProfile
  let x := gridPt N i
  have hN : 1 ≤ N := by omega
  have hdx : 0 < Δx N := Δx_pos hN
  have hiN : i ≤ N := by
    by_contra hgt
    have hi_pos : (N : ℤ) < i := not_le.mp hgt
    have hx_pos : 0 < x := by
      dsimp only [x]; rw [gridPt_apply]
      exact mul_pos (by exact_mod_cast sub_pos.mpr hi_pos) hdx
    linarith [hgrid_mem.2]
  have hnl_eq := nonlocalOp_chiBump_subinterval_eq hk x
  have hdisc_eq : discreteQNLOp N r γ_δ (fun m ↦ chiBump (gridPt N m)) i =
      ∑ j ∈ Finset.Icc 1 r,
        ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
          ((chiBump (x + (j : ℝ) * Δx N) - 2 * chiBump x + chiBump (x - (j : ℝ) * Δx N)) /
            ((j : ℝ) * Δx N) ^ 2) * (s ^ 2 * γ_δ s) := by
    rw [discreteQNLOp_of_le N r γ_δ _ hiN]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp : gridPt N (i + (j : ℤ)) = x + (j : ℝ) * Δx N := by
      dsimp only [x]; rw [gridPt_apply, gridPt_apply]; push_cast; ring
    have hm : gridPt N (i - (j : ℤ)) = x - (j : ℝ) * Δx N := by
      dsimp only [x]; rw [gridPt_apply, gridPt_apply]; push_cast; ring
    rw [hp, hm, weight2_def, intervalIntegral.integral_const_mul]
  rw [hdisc_eq, hnl_eq, ← Finset.sum_sub_distrib]
  have hsum_lo := Finset.sum_le_sum fun j (hj : j ∈ Finset.Icc 1 r) ↦
    chiBump_subinterval_truncation_ge hk hgrid_mem (show j ∈ Finset.Icc 1 k from hj)
  have hteles : ∑ j ∈ Finset.Icc 1 r,
      (3 / (2 * δ ^ 3)) * ((Δx N) ^ 5 / 15) *
        (2 * ((j : ℝ) ^ 4 - ((j - 1 : ℕ) : ℝ) ^ 4)) = (1 / 80 : ℝ) * Δx N := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have htele : ∑ j ∈ Finset.Icc 1 r, ((j : ℝ) ^ 4 - ((j - 1 : ℕ) : ℝ) ^ 4) = (r : ℝ) ^ 4 := by
      have hbij : ∑ j ∈ Finset.Icc 1 r, ((j : ℝ) ^ 4 - ((j - 1 : ℕ) : ℝ) ^ 4) =
          ∑ m ∈ Finset.range r, (((m + 1 : ℕ) : ℝ) ^ 4 - (m : ℝ) ^ 4) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro m hm; simp only [Finset.mem_range] at hm; exact ⟨m + 1, by simp [hm], by omega⟩
        · intro j hj; have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1; rw [show j - 1 + 1 = j by omega]
      rw [hbij, Finset.sum_range_sub (fun m : ℕ ↦ (m : ℝ) ^ 4) r]; simp
    rw [htele, Δx_def]
    have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    dsimp only [N, r, δ]; push_cast; field_simp [hk0]; norm_num
  dsimp only [N, r, δ, γ_δ, x] at hsum_lo hteles ⊢
  linarith

/-- Sharp `O(Δx)` nonlocal truncation lower bound on `C^3` stationary solution `chiBump`:
at `x_i = -1 / 2` with `δ = 1 / 16` and `Δt = Δx^2 / 4`, the single-step truncation error of
`discreteQNLOp` is bounded below by `(1 / 80) * Δt * Δx`, exceeding `C Δt (Δx^2 + Δt)` for every
constant `C > 0`. -/
theorem erratum_nonlocal_o_dx2_failure :
    let δ : ℝ := 1 / 16
    let T : ℝ := 1
    let γ_δ := rescaledKernel δ constKernelProfile
    let u : ℝ → ℝ → ℝ := fun x _ ↦ chiBump x
    let f : ℝ → ℝ → ℝ := fun x _ ↦ -qnlOp δ γ_δ chiBump x
    IsQNLSolution δ T γ_δ u f chiBump ∧
      ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T) ∧
      nonlocalOp δ γ_δ chiBump 0 = transitionalOp δ γ_δ chiBump 0 ∧
      (∀ C : ℝ, 0 < C →
        ∃ (N r N_T : ℕ) (i : ℤ) (n : ℕ),
          1 ≤ N ∧ 1 ≤ r ∧ r ≤ N ∧ 1 ≤ N_T ∧ horizon N r = δ ∧
          Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4 ∧ i ∈ interiorIdx N ∧ i ≤ N ∧ n < N_T ∧
          C * Δt T N_T * ((Δx N) ^ 2 + Δt T N_T) <
            |u (gridPt N i) (timePt T N_T n) + Δt T N_T *
                (discreteQNLOp N r γ_δ (fun k ↦ u (gridPt N k) (timePt T N_T n)) i +
                  f (gridPt N i) (timePt T N_T n)) -
              u (gridPt N i) (timePt T N_T (n + 1))|) := by
  dsimp only
  obtain ⟨_, hu_sol, hu_cd, hmatch, _⟩ := intendedDomain_satisfies_isQNLSolution_convergence
  refine ⟨hu_sol, hu_cd, hmatch, fun C hC ↦ ?_⟩
  let δ : ℝ := 1 / 16
  let T : ℝ := 1
  let γ_δ := rescaledKernel δ constKernelProfile
  let u : ℝ → ℝ → ℝ := fun x _ ↦ chiBump x
  let f : ℝ → ℝ → ℝ := fun x _ ↦ -qnlOp δ γ_δ chiBump x
  let k : ℕ := Nat.ceil (80 * C) + 1
  have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk_gt : 80 * C < (k : ℝ) := by
    have hle : 80 * C ≤ (Nat.ceil (80 * C) : ℝ) := Nat.le_ceil _
    have hlt : (Nat.ceil (80 * C) : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    linarith
  let N : ℕ := 16 * k
  let r : ℕ := k
  let N_T : ℕ := 1024 * k ^ 2
  let i : ℤ := 8 * (k : ℤ)
  have hN : 1 ≤ N := by omega
  have hr : 1 ≤ r := hk
  have hrN : r ≤ N := by omega
  have hNT : 1 ≤ N_T := Nat.mul_pos (by decide) (pow_pos hk 2)
  have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hhor : horizon N r = δ := by
    rw [horizon_def, Δx_def]; dsimp only [N, r, δ]; push_cast; field_simp [hk0]
  have hcfl : Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4 := by
    rw [Δt_def, Δx_def]; dsimp only [T, N_T, N]; push_cast; field_simp [hk0]; norm_num
  have hi_mem : i ∈ interiorIdx N := by rw [mem_interiorIdx]; omega
  have hi_le : i ≤ N := by dsimp only [N, i]; omega
  have hgrid : gridPt N i = -1 / 2 := by
    rw [gridPt_apply, Δx_def]; dsimp only [N, i]; push_cast; field_simp [hk0]; norm_num
  have hlow := nonlocal_chiBump_truncation_lower hk
    (show gridPt (16 * k) i ∈ Icc (-9 / 16 : ℝ) (-7 / 16) by
      change gridPt N i ∈ _; rw [hgrid]; constructor <;> norm_num)
  have hdt_pos : 0 < Δt T N_T := Δt_pos (by norm_num [T]) hNT
  have hdx_pos : 0 < Δx N := Δx_pos hN
  have hqnl_eq : qnlOp δ γ_δ chiBump (gridPt N i) = nonlocalOp δ γ_δ chiBump (gridPt N i) := by
    rw [hgrid, qnlOp_of_lt_zero δ γ_δ chiBump (by norm_num)]
  have herr_eq :
      |u (gridPt N i) (timePt T N_T 0) + Δt T N_T *
          (discreteQNLOp N r γ_δ (fun m ↦ u (gridPt N m) (timePt T N_T 0)) i +
            f (gridPt N i) (timePt T N_T 0)) -
        u (gridPt N i) (timePt T N_T (0 + 1))| =
      Δt T N_T * |discreteQNLOp N r γ_δ (fun m ↦ chiBump (gridPt N m)) i -
        nonlocalOp δ γ_δ chiBump (gridPt N i)| := by
    dsimp only [u, f]
    rw [hqnl_eq,
      show chiBump (gridPt N i) + Δt T N_T *
          (discreteQNLOp N r γ_δ (fun m ↦ chiBump (gridPt N m)) i +
            -nonlocalOp δ γ_δ chiBump (gridPt N i)) - chiBump (gridPt N i) =
        Δt T N_T * (discreteQNLOp N r γ_δ (fun m ↦ chiBump (gridPt N m)) i -
          nonlocalOp δ γ_δ chiBump (gridPt N i)) by ring,
      abs_mul, abs_of_pos hdt_pos]
  have hcmp : C * ((Δx N) ^ 2 + Δt T N_T) < (1 / 80 : ℝ) * Δx N := by
    have hdt_eq : Δt T N_T = (1 / 4) * (Δx N) ^ 2 := by
      rw [Δt_def, Δx_def]; dsimp only [T, N_T, N]; push_cast; field_simp [hk0]; norm_num
    rw [hdt_eq, Δx_def]
    dsimp only [N]
    push_cast
    rw [← sub_pos]
    have hfac : (1 / 80 : ℝ) * (16 * (k : ℝ))⁻¹ -
        C * ((16 * (k : ℝ))⁻¹ ^ 2 + 1 / 4 * (16 * (k : ℝ))⁻¹ ^ 2) =
        (64 * (k : ℝ) - 400 * C) / (80 * 16 * 64 * (k : ℝ) ^ 2) := by
      field_simp [hk0]
      ring
    rw [hfac]
    exact div_pos (by linarith) (by positivity)
  refine ⟨N, r, N_T, i, 0, hN, hr, hrN, hNT, hhor, hcfl, hi_mem, hi_le, hNT, ?_⟩
  rw [herr_eq]
  calc
    C * Δt T N_T * ((Δx N) ^ 2 + Δt T N_T)
      = Δt T N_T * (C * ((Δx N) ^ 2 + Δt T N_T)) := by ring
    _ < Δt T N_T * ((1 / 80 : ℝ) * Δx N) := mul_lt_mul_of_pos_left hcmp hdt_pos
    _ ≤ Δt T N_T * |discreteQNLOp N r γ_δ (fun m ↦ chiBump (gridPt N m)) i -
          nonlocalOp δ γ_δ chiBump (gridPt N i)| :=
        mul_le_mul_of_nonneg_left (hlow.trans (le_abs_self _)) hdt_pos.le

end NonlocalOrderFailure

/-! ### 2. Smooth Test Function, Summation by Parts, and Global `O(Δx^2)` Failure -/

section GlobalOrderFailure

private noncomputable def testL0 (x : ℝ) : ℝ := leftQuarticSpline (-9 / 16) x
private noncomputable def testL1 (x : ℝ) : ℝ := if -9 / 16 ≤ x then 4 * (x + 9 / 16) ^ 3 else 0
private noncomputable def testL2 (x : ℝ) : ℝ := if -9 / 16 ≤ x then 12 * (x + 9 / 16) ^ 2 else 0
private noncomputable def testR0 (x : ℝ) : ℝ := rightQuarticSpline (-7 / 16) x
private noncomputable def testR1 (x : ℝ) : ℝ := if x ≤ -7 / 16 then -4 * (-7 / 16 - x) ^ 3 else 0
private noncomputable def testR2 (x : ℝ) : ℝ := if x ≤ -7 / 16 then 12 * (-7 / 16 - x) ^ 2 else 0

private lemma hasDerivAt_testL0 (x : ℝ) : HasDerivAt testL0 (testL1 x) x := by
  refine (hasDerivAt_leftQuarticSpline (-9 / 16) x).congr_deriv ?_
  dsimp only [testL1]; split_ifs <;> ring

private lemma hasDerivAt_testL1 (x : ℝ) : HasDerivAt testL1 (testL2 x) x := by
  have hraw : HasDerivAt (fun y ↦ if -9 / 16 ≤ y then 4 * (y - (-9 / 16)) ^ 3 else 0)
      (if -9 / 16 ≤ x then 12 * (x - (-9 / 16)) ^ 2 else 0) x := by
    refine @hasDerivAt_piecewise_ge (fun y ↦ 4 * (y - (-9 / 16)) ^ 3)
      (fun y ↦ 12 * (y - (-9 / 16)) ^ 2) (-9 / 16) (by simp) (by simp) (fun y ↦ ?_) x
    have hsub : HasDerivAt (fun z : ℝ ↦ z - (-9 / 16 : ℝ)) 1 y := by
      simpa using (hasDerivAt_id y).sub_const (-9 / 16 : ℝ)
    simpa [mul_one] using ((hsub.fun_pow 3).const_mul 4).congr_deriv (by ring)
  refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · dsimp only [testL1]; split_ifs <;> ring
  · dsimp only [testL2]; split_ifs <;> ring

private lemma hasDerivAt_testR0 (x : ℝ) : HasDerivAt testR0 (testR1 x) x :=
  hasDerivAt_rightQuarticSpline (-7 / 16) x

private lemma hasDerivAt_testR1 (x : ℝ) : HasDerivAt testR1 (testR2 x) x := by
  have heq1 : (fun y : ℝ ↦ -4 * (-7 / 16 - y) ^ 3) =
      fun y ↦ -4 * (-y - (7 / 16 : ℝ)) ^ 3 := by ext y; ring
  have heq2 : (fun y : ℝ ↦ 12 * (-7 / 16 - y) ^ 2) =
      fun y ↦ 12 * (-y - (7 / 16 : ℝ)) ^ 2 := by ext y; ring
  have hL : ∀ z : ℝ,
      HasDerivAt (fun y ↦ if 7 / 16 ≤ y then 4 * (y - 7 / 16) ^ 3 else 0)
        (if 7 / 16 ≤ z then 12 * (z - 7 / 16) ^ 2 else 0) z := fun z ↦ by
    refine @hasDerivAt_piecewise_ge (fun y ↦ 4 * (y - 7 / 16) ^ 3)
      (fun y ↦ 12 * (y - 7 / 16) ^ 2) (7 / 16) (by simp) (by simp) (fun y ↦ ?_) z
    have hsub : HasDerivAt (fun w : ℝ ↦ w - (7 / 16 : ℝ)) 1 y := by
      simpa using (hasDerivAt_id y).sub_const (7 / 16 : ℝ)
    simpa [mul_one] using ((hsub.fun_pow 3).const_mul 4).congr_deriv (by ring)
  have hcomp := ((hL (-x)).comp x (hasDerivAt_neg x)).neg
  have hfn : (fun y : ℝ ↦ -(if 7 / 16 ≤ -y then 4 * (-y - 7 / 16) ^ 3 else 0)) = testR1 := by
    ext y
    dsimp only [testR1]
    by_cases hy : y ≤ -7 / 16
    · have hy' : 7 / 16 ≤ -y := by linarith
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hy' h, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
      ring
    · have hy' : ¬ (7 / 16 ≤ -y) := by linarith
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy', ite_eq_right_iff.mpr fun h ↦ absurd h hy,
        neg_zero]
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    (congrFun hfn y).symm)).congr_deriv ?_
  dsimp only [testR2]
  by_cases hx : x ≤ -7 / 16
  · have hx' : 7 / 16 ≤ -x := by linarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx' h, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    ring
  · have hx' : ¬ (7 / 16 ≤ -x) := by linarith
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx', ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    ring

private noncomputable def testPsi (x : ℝ) : ℝ := testL0 x * testR0 x

private noncomputable def testPsi1 (x : ℝ) : ℝ := testL1 x * testR0 x + testL0 x * testR1 x

private noncomputable def testPsi2 (x : ℝ) : ℝ :=
  testL2 x * testR0 x + 2 * testL1 x * testR1 x + testL0 x * testR2 x

private lemma hasDerivAt_testPsi (x : ℝ) : HasDerivAt testPsi (testPsi1 x) x :=
  (hasDerivAt_testL0 x).fun_mul (hasDerivAt_testR0 x)

private lemma hasDerivAt_testPsi1 (x : ℝ) : HasDerivAt testPsi1 (testPsi2 x) x := by
  have ha := (hasDerivAt_testL1 x).fun_mul (hasDerivAt_testR0 x)
  have hb := (hasDerivAt_testL0 x).fun_mul (hasDerivAt_testR1 x)
  exact (ha.fun_add hb).congr_deriv (by dsimp only [testPsi2]; ring)

private lemma testPsi_nonneg (x : ℝ) : 0 ≤ testPsi x := by
  dsimp only [testPsi, testL0, testR0]
  rw [leftQuarticSpline_def, rightQuarticSpline_def]
  split_ifs <;> positivity

private lemma testPsi_le_one (x : ℝ) : testPsi x ≤ 1 := by
  dsimp only [testPsi, testL0, testR0]
  rw [leftQuarticSpline_def, rightQuarticSpline_def]
  split_ifs with h1 h2
  · have ha : 0 ≤ x - (-9 / 16 : ℝ) := by linarith
    have hb : x - (-9 / 16 : ℝ) ≤ 1 := by linarith
    have hc : 0 ≤ (-7 / 16 : ℝ) - x := by linarith
    have hd : (-7 / 16 : ℝ) - x ≤ 1 := by linarith
    exact (mul_le_mul (pow_le_one₀ ha hb) (pow_le_one₀ hc hd) (by positivity) zero_le_one).trans_eq
      (one_mul 1)
  · norm_num
  · norm_num
  · norm_num

private lemma testPsi_eq_zero_of_le (x : ℝ) (hx : x ≤ -9 / 16) : testPsi x = 0 := by
  dsimp only [testPsi, testL0]
  rw [leftQuarticSpline_def]
  rcases lt_or_eq_of_le hx with hlt | rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge, zero_mul]
  · simp

private lemma testPsi_eq_zero_of_ge (x : ℝ) (hx : -7 / 16 ≤ x) : testPsi x = 0 := by
  dsimp only [testPsi, testR0]
  rw [rightQuarticSpline_def]
  rcases lt_or_eq_of_le hx with hlt | rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge, mul_zero]
  · simp

private lemma testPsi_lower_on_core {x : ℝ} (hx : x ∈ Icc (-17 / 32 : ℝ) (-15 / 32)) :
    (1 / 32 : ℝ) ^ 8 ≤ testPsi x := by
  dsimp only [testPsi, testL0, testR0]
  rw [leftQuarticSpline_def, rightQuarticSpline_def]
  have h1 : (-9 / 16 : ℝ) ≤ x := by linarith [hx.1]
  have h2 : x ≤ (-7 / 16 : ℝ) := by linarith [hx.2]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
  have ha : (1 / 32 : ℝ) ≤ x - (-9 / 16) := by linarith [hx.1]
  have hb : (1 / 32 : ℝ) ≤ (-7 / 16) - x := by linarith [hx.2]
  calc
    (1 / 32 : ℝ) ^ 8 = (1 / 32 : ℝ) ^ 4 * (1 / 32 : ℝ) ^ 4 := by ring
    _ ≤ (x - (-9 / 16)) ^ 4 * ((-7 / 16) - x) ^ 4 :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) ha 4)
          (pow_le_pow_left₀ (by norm_num) hb 4) (by positivity) (by positivity)

private lemma abs_testPsi2_le (x : ℝ) : |testPsi2 x| ≤ 4 := by
  by_cases h1 : -9 / 16 ≤ x
  · by_cases h2 : x ≤ -7 / 16
    · have hl0 : |testL0 x| ≤ 1 := by
        dsimp only [testL0]
        rw [leftQuarticSpline_def, ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (by linarith) (by linarith)
      have hr0 : |testR0 x| ≤ 1 := by
        dsimp only [testR0]
        rw [rightQuarticSpline_def, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (by linarith) (by linarith)
      have hl1 : |testL1 x| ≤ 1 := by
        have hx0 : 0 ≤ x + 9 / 16 := by linarith
        dsimp only [testL1]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, abs_of_nonneg (by positivity)]
        have hp : (x + 9 / 16) ^ 3 ≤ (1 / 8 : ℝ) ^ 3 :=
          pow_le_pow_left₀ hx0 (by linarith) 3
        linarith
      have hr1 : |testR1 x| ≤ 1 := by
        have hx0 : 0 ≤ -7 / 16 - x := by linarith
        dsimp only [testR1]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, abs_mul, abs_neg,
          abs_of_pos (by norm_num), abs_of_nonneg (by positivity)]
        have hp : (-7 / 16 - x) ^ 3 ≤ (1 / 8 : ℝ) ^ 3 :=
          pow_le_pow_left₀ hx0 (by linarith) 3
        linarith
      have hl2 : |testL2 x| ≤ 1 := by
        dsimp only [testL2]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, abs_of_nonneg (by positivity)]
        have hp : (x + 9 / 16) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith
      have hr2 : |testR2 x| ≤ 1 := by
        dsimp only [testR2]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, abs_of_nonneg (by positivity)]
        have hp : (-7 / 16 - x) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith
      dsimp only [testPsi2]
      calc
        |testL2 x * testR0 x + 2 * testL1 x * testR1 x + testL0 x * testR2 x|
          ≤ |testL2 x * testR0 x| + |2 * testL1 x * testR1 x| + |testL0 x * testR2 x| := by
              exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = |testL2 x| * |testR0 x| + 2 * (|testL1 x| * |testR1 x|) + |testL0 x| * |testR2 x| := by
              simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
        _ ≤ 1 * 1 + 2 * (1 * 1) + 1 * 1 := by
              nlinarith [abs_nonneg (testL2 x), abs_nonneg (testR0 x), abs_nonneg (testL1 x),
                abs_nonneg (testR1 x), abs_nonneg (testL0 x), abs_nonneg (testR2 x)]
        _ = 4 := by norm_num
    · have hr0 : testR0 x = 0 := by
        dsimp only [testR0]
        rw [rightQuarticSpline_def, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      have hr1 : testR1 x = 0 := by
        dsimp only [testR1]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      have hr2 : testR2 x = 0 := by
        dsimp only [testR2]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      dsimp only [testPsi2]
      rw [hr0, hr1, hr2]
      norm_num
  · have hl0 : testL0 x = 0 := by
      dsimp only [testL0]
      rw [leftQuarticSpline_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    have hl1 : testL1 x = 0 := by
      dsimp only [testL1]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    have hl2 : testL2 x = 0 := by
      dsimp only [testL2]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    dsimp only [testPsi2]
    rw [hl0, hl1, hl2]
    norm_num

private lemma abs_second_diff_le_of_hasDerivAt {g g₁ g₂ : ℝ → ℝ}
    (hd₁ : ∀ y : ℝ, HasDerivAt g (g₁ y) y) (hd₂ : ∀ y : ℝ, HasDerivAt g₁ (g₂ y) y)
    {M₂ : ℝ} (hM₂ : ∀ y : ℝ, |g₂ y| ≤ M₂) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    |(g (x + h) - 2 * g x + g (x - h)) / h ^ 2| ≤ 2 * M₂ := by
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope g g₁ (by linarith : x < x + h)
    (fun y _ ↦ (hd₁ y).continuousAt.continuousWithinAt) (fun y _ ↦ hd₁ y)
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope g g₁ (by linarith : x - h < x)
    (fun y _ ↦ (hd₁ y).continuousAt.continuousWithinAt) (fun y _ ↦ hd₁ y)
  have hc₂₁ : c₂ < c₁ := lt_trans hc₂_mem.2 hc₁_mem.1
  obtain ⟨c₃, _, hc₃_eq⟩ := exists_hasDerivAt_eq_slope g₁ g₂ hc₂₁
    (fun y _ ↦ (hd₂ y).continuousAt.continuousWithinAt) (fun y _ ↦ hd₂ y)
  have h1 : g₁ c₁ = (g (x + h) - g x) / h := by
    rw [hc₁_eq, add_sub_cancel_left]
  have h2 : g₁ c₂ = (g x - g (x - h)) / h := by
    rw [hc₂_eq, sub_sub_cancel]
  have hdiff : (g (x + h) - 2 * g x + g (x - h)) / h ^ 2 = (g₁ c₁ - g₁ c₂) / h := by
    rw [h1, h2]; field_simp [hh.ne']; ring
  have hslope : g₁ c₁ - g₁ c₂ = (c₁ - c₂) * g₂ c₃ := by
    rw [hc₃_eq]; field_simp [(sub_pos.mpr hc₂₁).ne']
  rw [hdiff, hslope, mul_div_assoc, abs_mul, abs_div, abs_of_pos (sub_pos.mpr hc₂₁),
    abs_of_pos hh, show (c₁ - c₂) * (|g₂ c₃| / h) = |g₂ c₃| * ((c₁ - c₂) / h) by ring]
  have hdist : c₁ - c₂ ≤ 2 * h := by linarith [hc₁_mem.2, hc₂_mem.1]
  have hdiv : (c₁ - c₂) / h ≤ 2 := (div_le_iff₀ hh).mpr (by linarith)
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg (g₂ c₃)).trans (hM₂ c₃)
  calc
    |g₂ c₃| * ((c₁ - c₂) / h) ≤ M₂ * 2 :=
      mul_le_mul (hM₂ c₃) hdiv (div_nonneg (sub_pos.mpr hc₂₁).le hh.le) hM₂_nn
    _ = 2 * M₂ := by ring

private lemma abs_discreteQNLOp_testPsi_le {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    {k : ℤ} (hkN : k ≤ N) :
    |discreteQNLOp N r (rescaledKernel (horizon N r) constKernelProfile)
        (fun m ↦ testPsi (gridPt N m)) k| ≤ 8 := by
  let γ_δ := rescaledKernel (horizon N r) constKernelProfile
  have hdx : 0 < Δx N := Δx_pos hN
  rw [discreteQNLOp_of_le N r γ_δ _ hkN]
  calc
    |∑ j ∈ Finset.Icc 1 r,
        (testPsi (gridPt N (k + (j : ℤ))) - 2 * testPsi (gridPt N k) +
          testPsi (gridPt N (k - (j : ℤ)))) / ((j : ℝ) * Δx N) ^ 2 * weight2 N γ_δ j|
      ≤ ∑ j ∈ Finset.Icc 1 r,
          |(testPsi (gridPt N (k + (j : ℤ))) - 2 * testPsi (gridPt N k) +
            testPsi (gridPt N (k - (j : ℤ)))) / ((j : ℝ) * Δx N) ^ 2 * weight2 N γ_δ j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 r, 8 * weight2 N γ_δ j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjx : 0 < (j : ℝ) * Δx N := mul_pos (by exact_mod_cast hj1) hdx
        have hp : gridPt N (k + (j : ℤ)) = gridPt N k + (j : ℝ) * Δx N := by
          rw [gridPt_apply, gridPt_apply]; push_cast; ring
        have hm : gridPt N (k - (j : ℤ)) = gridPt N k - (j : ℝ) * Δx N := by
          rw [gridPt_apply, gridPt_apply]; push_cast; ring
        have hq := abs_second_diff_le_of_hasDerivAt hasDerivAt_testPsi hasDerivAt_testPsi1
          abs_testPsi2_le (gridPt N k) hjx
        have hw_nn : 0 ≤ weight2 N γ_δ j :=
          weight2_nonneg (rescaledKernel_nonneg isQNLProfile_constKernelProfile
            (horizon_nonneg N r)) N j
        rw [abs_mul, abs_of_nonneg hw_nn, hp, hm]
        exact mul_le_mul_of_nonneg_right (by linarith) hw_nn
    _ = 8 * ∑ j ∈ Finset.Icc 1 r, weight2 N γ_δ j := by rw [← Finset.mul_sum]
    _ = 8 := by rw [sum_weight2_eq_one isQNLProfile_constKernelProfile hN hr, mul_one]

private lemma summation_by_parts_chi {m : ℕ} (hm : 1 ≤ m) (γ_δ : ℝ → ℝ) (e : ℤ → ℝ) :
    let N : ℕ := 32 * m
    let r : ℕ := 2 * m
    let S₁ := Finset.Icc (14 * (m : ℤ)) (18 * (m : ℤ))
    let S₂ := Finset.Icc (12 * (m : ℤ)) (20 * (m : ℤ))
    ∑ i ∈ S₁, testPsi (gridPt N i) * discreteQNLOp N r γ_δ e i =
      ∑ k ∈ S₂, e k * discreteQNLOp N r γ_δ (fun p ↦ testPsi (gridPt N p)) k := by
  dsimp only
  let N : ℕ := 32 * m
  let r : ℕ := 2 * m
  let S₁ := Finset.Icc (14 * (m : ℤ)) (18 * (m : ℤ))
  let S₂ := Finset.Icc (12 * (m : ℤ)) (20 * (m : ℤ))
  let ψ : ℤ → ℝ := fun p ↦ testPsi (gridPt N p)
  have hN : 1 ≤ N := by omega
  have hdx_pos : 0 < Δx N := Δx_pos hN
  have hψ_zero : ∀ p : ℤ, p ∉ S₁ → ψ p = 0 := fun p hp ↦ by
    simp only [S₁, Finset.mem_Icc, not_and, not_le] at hp
    have hgrid_lt_or : gridPt N p ≤ -9 / 16 ∨ -7 / 16 ≤ gridPt N p := by
      have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
      by_cases hlo : p < 14 * (m : ℤ)
      · left
        have hp1 : p - (N : ℤ) ≤ -18 * (m : ℤ) := by dsimp only [N]; omega
        have hp2 : ((p - N : ℤ) : ℝ) * Δx N ≤ (-18 * (m : ℝ)) * Δx N :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hp1) hdx_pos.le
        have hval : (-18 * (m : ℝ)) * Δx N = -9 / 16 := by
          rw [Δx_def]; dsimp only [N]; push_cast; field_simp [hm0]; norm_num
        rw [gridPt_apply]; linarith
      · right
        have hhi : 18 * (m : ℤ) < p := hp (not_lt.mp hlo)
        have hp1 : -14 * (m : ℤ) ≤ p - (N : ℤ) := by dsimp only [N]; omega
        have hp2 : (-14 * (m : ℝ)) * Δx N ≤ ((p - N : ℤ) : ℝ) * Δx N :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hp1) hdx_pos.le
        have hval : (-14 * (m : ℝ)) * Δx N = -7 / 16 := by
          rw [Δx_def]; dsimp only [N]; push_cast; field_simp [hm0]; norm_num
        rw [gridPt_apply]; linarith
    rcases hgrid_lt_or with hlt | hgt
    · exact testPsi_eq_zero_of_le (gridPt N p) hlt
    · exact testPsi_eq_zero_of_ge (gridPt N p) hgt
  have hLHS : ∑ i ∈ S₁, ψ i * discreteQNLOp N r γ_δ e i =
      ∑ j ∈ Finset.Icc 1 r, (weight2 N γ_δ j / ((j : ℝ) * Δx N) ^ 2) *
        ∑ i ∈ S₁, ψ i * (e (i + (j : ℤ)) - 2 * e i + e (i - (j : ℤ))) := by
    have hrew : ∑ i ∈ S₁, ψ i * discreteQNLOp N r γ_δ e i =
        ∑ i ∈ S₁, ∑ j ∈ Finset.Icc 1 r,
          (weight2 N γ_δ j / ((j : ℝ) * Δx N) ^ 2) *
            (ψ i * (e (i + (j : ℤ)) - 2 * e i + e (i - (j : ℤ)))) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiN : i ≤ N := by
        simp only [S₁, Finset.mem_Icc] at hi; dsimp only [N]; omega
      rw [discreteQNLOp_of_le N r γ_δ e hiN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
  have hRHS : ∑ k ∈ S₂, e k * discreteQNLOp N r γ_δ ψ k =
      ∑ j ∈ Finset.Icc 1 r, (weight2 N γ_δ j / ((j : ℝ) * Δx N) ^ 2) *
        ∑ k ∈ S₂, e k * (ψ (k + (j : ℤ)) - 2 * ψ k + ψ (k - (j : ℤ))) := by
    have hrew : ∑ k ∈ S₂, e k * discreteQNLOp N r γ_δ ψ k =
        ∑ k ∈ S₂, ∑ j ∈ Finset.Icc 1 r,
          (weight2 N γ_δ j / ((j : ℝ) * Δx N) ^ 2) *
            (e k * (ψ (k + (j : ℤ)) - 2 * ψ k + ψ (k - (j : ℤ)))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k ≤ N := by
        simp only [S₂, Finset.mem_Icc] at hk; dsimp only [N]; omega
      rw [discreteQNLOp_of_le N r γ_δ ψ hkN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  congr 1
  have hj_le : j ≤ r := (Finset.mem_Icc.mp hj).2
  have hshift_p : ∑ i ∈ S₁, ψ i * e (i + (j : ℤ)) = ∑ k ∈ S₂, e k * ψ (k - (j : ℤ)) := by
    have hsum1 : ∑ i ∈ S₁, ψ i * e (i + (j : ℤ)) =
        ∑ k ∈ Finset.Icc (14 * (m : ℤ) + j) (18 * (m : ℤ) + j), e k * ψ (k - (j : ℤ)) := by
      refine Finset.sum_bij (fun i _ ↦ i + (j : ℤ)) ?_ ?_ ?_ ?_
      · intro i hi; simp only [S₁, Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ _ i₂ _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨k - (j : ℤ), by simp only [S₁, Finset.mem_Icc]; omega, by ring⟩
      · intro i _; simp only [add_sub_cancel_right]; ring
    have hsub : Finset.Icc (14 * (m : ℤ) + j) (18 * (m : ℤ) + j) ⊆ S₂ := by
      intro k hk; simp only [S₂, Finset.mem_Icc] at hk ⊢; dsimp only [r] at hj_le; omega
    rw [hsum1]
    refine Finset.sum_subset hsub fun k _ hk_not ↦ ?_
    have hk_not_S1 : k - (j : ℤ) ∉ S₁ := by
      simp only [S₁, Finset.mem_Icc] at hk_not ⊢; omega
    rw [hψ_zero _ hk_not_S1, mul_zero]
  have hshift_0 : ∑ i ∈ S₁, ψ i * e i = ∑ k ∈ S₂, e k * ψ k := by
    have hsub : S₁ ⊆ S₂ := by
      intro k hk; simp only [S₁, S₂, Finset.mem_Icc] at hk ⊢; omega
    calc
      ∑ i ∈ S₁, ψ i * e i = ∑ i ∈ S₁, e i * ψ i := Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = ∑ k ∈ S₂, e k * ψ k := Finset.sum_subset hsub fun k _ hk_not ↦ by
            rw [hψ_zero _ hk_not, mul_zero]
  have hshift_m : ∑ i ∈ S₁, ψ i * e (i - (j : ℤ)) = ∑ k ∈ S₂, e k * ψ (k + (j : ℤ)) := by
    have hsum1 : ∑ i ∈ S₁, ψ i * e (i - (j : ℤ)) =
        ∑ k ∈ Finset.Icc (14 * (m : ℤ) - j) (18 * (m : ℤ) - j), e k * ψ (k + (j : ℤ)) := by
      refine Finset.sum_bij (fun i _ ↦ i - (j : ℤ)) ?_ ?_ ?_ ?_
      · intro i hi; simp only [S₁, Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ _ i₂ _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨k + (j : ℤ), by simp only [S₁, Finset.mem_Icc]; omega, by ring⟩
      · intro i _; simp only [sub_add_cancel]; ring
    have hsub : Finset.Icc (14 * (m : ℤ) - j) (18 * (m : ℤ) - j) ⊆ S₂ := by
      intro k hk; simp only [S₂, Finset.mem_Icc] at hk ⊢; dsimp only [r] at hj_le; omega
    rw [hsum1]
    refine Finset.sum_subset hsub fun k _ hk_not ↦ ?_
    have hk_not_S1 : k + (j : ℤ) ∉ S₁ := by
      simp only [S₁, Finset.mem_Icc] at hk_not ⊢; omega
    rw [hψ_zero _ hk_not_S1, mul_zero]
  have hsplit_lhs : ∑ i ∈ S₁, ψ i * (e (i + (j : ℤ)) - 2 * e i + e (i - (j : ℤ))) =
      (∑ i ∈ S₁, ψ i * e (i + (j : ℤ))) - 2 * (∑ i ∈ S₁, ψ i * e i) +
        (∑ i ∈ S₁, ψ i * e (i - (j : ℤ))) := by
    have h_eq : ∀ i ∈ S₁, ψ i * (e (i + (j : ℤ)) - 2 * e i + e (i - (j : ℤ))) =
        ψ i * e (i + (j : ℤ)) - 2 * (ψ i * e i) + ψ i * e (i - (j : ℤ)) := fun i _ ↦ by ring
    rw [Finset.sum_congr rfl h_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  have hsplit_rhs : ∑ k ∈ S₂, e k * (ψ (k + (j : ℤ)) - 2 * ψ k + ψ (k - (j : ℤ))) =
      (∑ k ∈ S₂, e k * ψ (k + (j : ℤ))) - 2 * (∑ k ∈ S₂, e k * ψ k) +
        (∑ k ∈ S₂, e k * ψ (k - (j : ℤ))) := by
    have h_eq : ∀ k ∈ S₂, e k * (ψ (k + (j : ℤ)) - 2 * ψ k + ψ (k - (j : ℤ))) =
        e k * ψ (k + (j : ℤ)) - 2 * (e k * ψ k) + e k * ψ (k - (j : ℤ)) := fun k _ ↦ by ring
    rw [Finset.sum_congr rfl h_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  rw [hsplit_lhs, hsplit_rhs, hshift_p, hshift_0, hshift_m]
  ring

private lemma chiBump_weighted_mass_lower {m : ℕ} (hm : 1 ≤ m) :
    let N : ℕ := 32 * m
    let S₁ : Finset ℤ := Finset.Icc (14 * (m : ℤ)) (18 * (m : ℤ))
    (1 / 16 : ℝ) * (1 / 32 : ℝ) ^ 8 ≤ Δx N * ∑ i ∈ S₁, testPsi (gridPt N i) := by
  let N : ℕ := 32 * m
  let S₁ : Finset ℤ := Finset.Icc (14 * (m : ℤ)) (18 * (m : ℤ))
  let S_core : Finset ℤ := Finset.Icc (15 * (m : ℤ)) (17 * (m : ℤ))
  have hN : 1 ≤ N := by omega
  have hdx_pos : 0 < Δx N := Δx_pos hN
  have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hsub : S_core ⊆ S₁ := fun i hi ↦ by
    simp only [S_core, S₁, Finset.mem_Icc] at hi ⊢; omega
  have hle1 : ∑ i ∈ S_core, (1 / 32 : ℝ) ^ 8 ≤ ∑ i ∈ S_core, testPsi (gridPt N i) := by
    refine Finset.sum_le_sum fun i hi ↦ testPsi_lower_on_core ?_
    simp only [S_core, Finset.mem_Icc] at hi
    have hp1 : (-17 * (m : ℝ)) * Δx N ≤ ((i - N : ℤ) : ℝ) * Δx N :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by dsimp only [N]; omega : -17 * (m : ℤ) ≤ i - N)) hdx_pos.le
    have hp2 : ((i - N : ℤ) : ℝ) * Δx N ≤ (-15 * (m : ℝ)) * Δx N :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by dsimp only [N]; omega : i - N ≤ -15 * (m : ℤ))) hdx_pos.le
    have hv1 : (-17 * (m : ℝ)) * Δx N = -17 / 32 := by
      rw [Δx_def]; dsimp only [N]; push_cast; field_simp [hm0]
    have hv2 : (-15 * (m : ℝ)) * Δx N = -15 / 32 := by
      rw [Δx_def]; dsimp only [N]; push_cast; field_simp [hm0]
    rw [gridPt_apply]; exact ⟨by linarith, by linarith⟩
  have hle2 : ∑ i ∈ S_core, testPsi (gridPt N i) ≤ ∑ i ∈ S₁, testPsi (gridPt N i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ testPsi_nonneg _
  have hcard : 2 * (m : ℝ) ≤ (S_core.card : ℝ) := by
    dsimp only [S_core]; rw [Int.card_Icc]
    have h3 : (2 * (m : ℝ) + 1 : ℝ) = ((17 * (m : ℤ) + 1 - 15 * (m : ℤ)).toNat : ℝ) := by
      exact_mod_cast (by omega : 2 * (m : ℤ) + 1 = (17 * (m : ℤ) + 1 - 15 * (m : ℤ)).toNat)
    linarith
  have hconst :
      (1 / 16 : ℝ) * (1 / 32 : ℝ) ^ 8 ≤ Δx N * ((S_core.card : ℝ) * (1 / 32 : ℝ) ^ 8) := by
    calc
      (1 / 16 : ℝ) * (1 / 32 : ℝ) ^ 8 = Δx N * (2 * (m : ℝ) * (1 / 32 : ℝ) ^ 8) := by
        rw [Δx_def]; dsimp only [N]; push_cast; field_simp [hm0]; norm_num
      _ ≤ Δx N * ((S_core.card : ℝ) * (1 / 32 : ℝ) ^ 8) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) hdx_pos.le
  calc
    (1 / 16 : ℝ) * (1 / 32 : ℝ) ^ 8 ≤ Δx N * ((S_core.card : ℝ) * (1 / 32 : ℝ) ^ 8) := hconst
    _ = Δx N * ∑ _i ∈ S_core, (1 / 32 : ℝ) ^ 8 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Δx N * ∑ i ∈ S₁, testPsi (gridPt N i) :=
      mul_le_mul_of_nonneg_left (hle1.trans hle2) hdx_pos.le

private lemma chiBump_weighted_error_diff {m N_T : ℕ} {T : ℝ} (hm : 1 ≤ m) (hT : 0 < T)
    (hNT : 1 ≤ N_T) {u_disc : ℤ → ℕ → ℝ} {n : ℕ}
    (hstep : ∀ i ∈ Finset.Icc (14 * (m : ℤ)) (18 * (m : ℤ)),
      (u_disc i (n + 1) - u_disc i n) / Δt T N_T =
        discreteQNLOp (32 * m) (2 * m) (rescaledKernel (1 / 16) constKernelProfile)
          (fun k ↦ u_disc k n) i -
          qnlOp (1 / 16) (rescaledKernel (1 / 16) constKernelProfile) chiBump (gridPt (32 * m) i)) :
    let δ : ℝ := 1 / 16
    let N : ℕ := 32 * m
    let r : ℕ := 2 * m
    let γ_δ := rescaledKernel δ constKernelProfile
    let S₁ : Finset ℤ := Finset.Icc (14 * (m : ℤ)) (18 * (m : ℤ))
    let e : ℤ → ℕ → ℝ := fun k t ↦ chiBump (gridPt N k) - u_disc k t
    (Δx N * ∑ i ∈ S₁, testPsi (gridPt N i) * e i (n + 1)) -
        (Δx N * ∑ i ∈ S₁, testPsi (gridPt N i) * e i n) =
      Δt T N_T * (Δx N * ∑ i ∈ S₁, testPsi (gridPt N i) *
          discreteQNLOp N r γ_δ (fun k ↦ e k n) i) -
        Δt T N_T * (Δx N * ∑ i ∈ S₁, testPsi (gridPt N i) *
          (discreteQNLOp N r γ_δ (fun k ↦ chiBump (gridPt N k)) i -
            nonlocalOp δ γ_δ chiBump (gridPt N i))) := by
  let δ : ℝ := 1 / 16
  let N : ℕ := 32 * m
  let r : ℕ := 2 * m
  let γ_δ := rescaledKernel δ constKernelProfile
  let S₁ : Finset ℤ := Finset.Icc (14 * (m : ℤ)) (18 * (m : ℤ))
  let e : ℤ → ℕ → ℝ := fun k t ↦ chiBump (gridPt N k) - u_disc k t
  have hdx_pos : 0 < Δx N := Δx_pos (by omega)
  have hdt_pos : 0 < Δt T N_T := Δt_pos hT hNT
  have hterm_eq : ∀ i ∈ S₁,
      e i (n + 1) - e i n =
        Δt T N_T * (discreteQNLOp N r γ_δ (fun k ↦ e k n) i -
          (discreteQNLOp N r γ_δ (fun k ↦ chiBump (gridPt N k)) i -
            nonlocalOp δ γ_δ chiBump (gridPt N i))) := fun i hi ↦ by
    have hdisc := hstep i hi
    have hiN : i < N := by simp only [S₁, Finset.mem_Icc] at hi; dsimp only [N]; omega
    have hi_lt : gridPt N i < 0 := by
      rw [gridPt_apply]
      exact mul_neg_of_neg_of_pos (by exact_mod_cast sub_neg.mpr hiN) hdx_pos
    have hqnl_eq : qnlOp δ γ_δ chiBump (gridPt N i) = nonlocalOp δ γ_δ chiBump (gridPt N i) :=
      qnlOp_of_lt_zero δ γ_δ chiBump hi_lt
    have he_sub : (fun k ↦ e k n) = (fun k ↦ chiBump (gridPt N k)) - (fun k ↦ u_disc k n) := rfl
    rw [he_sub, discreteQNLOp_sub]
    have hstep_mul : u_disc i (n + 1) - u_disc i n =
        Δt T N_T * (discreteQNLOp N r γ_δ (fun k ↦ u_disc k n) i -
          nonlocalOp δ γ_δ chiBump (gridPt N i)) := by
      dsimp only [δ, γ_δ, N, r] at hqnl_eq hdisc ⊢
      rw [hqnl_eq] at hdisc
      field_simp [hdt_pos.ne'] at hdisc
      linarith
    dsimp only [e]; linarith
  dsimp only [S₁]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h1 : ∑ i ∈ S₁, (testPsi (gridPt N i) * e i (n + 1) - testPsi (gridPt N i) * e i n) =
      Δt T N_T * (∑ i ∈ S₁, testPsi (gridPt N i) * discreteQNLOp N r γ_δ (fun k ↦ e k n) i) -
        Δt T N_T * (∑ i ∈ S₁, testPsi (gridPt N i) *
          (discreteQNLOp N r γ_δ (fun k ↦ chiBump (gridPt N k)) i -
            nonlocalOp δ γ_δ chiBump (gridPt N i))) := by
    have ha : ∀ i ∈ S₁,
        testPsi (gridPt N i) * e i (n + 1) - testPsi (gridPt N i) * e i n =
          Δt T N_T * (testPsi (gridPt N i) * discreteQNLOp N r γ_δ (fun k ↦ e k n) i) -
            Δt T N_T * (testPsi (gridPt N i) *
              (discreteQNLOp N r γ_δ (fun k ↦ chiBump (gridPt N k)) i -
                nonlocalOp δ γ_δ chiBump (gridPt N i))) := fun i hi ↦ by
      rw [← mul_sub, hterm_eq i hi]; ring
    rw [Finset.sum_congr rfl ha, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [h1]; ring

private lemma chiBump_weighted_sbp_upper {m : ℕ} (hm : 1 ≤ m) {e : ℤ → ℝ} {E : ℝ}
    (hE_nn : 0 ≤ E) (he : ∀ k ∈ Finset.Icc (12 * (m : ℤ)) (20 * (m : ℤ)), |e k| ≤ E) :
    let N : ℕ := 32 * m
    let r : ℕ := 2 * m
    let γ_δ := rescaledKernel (1 / 16) constKernelProfile
    let S₁ : Finset ℤ := Finset.Icc (14 * (m : ℤ)) (18 * (m : ℤ))
    Δx N * ∑ i ∈ S₁, testPsi (gridPt N i) * discreteQNLOp N r γ_δ e i ≤ 8 * E := by
  let N : ℕ := 32 * m
  let r : ℕ := 2 * m
  let γ_δ := rescaledKernel (1 / 16) constKernelProfile
  let S₁ : Finset ℤ := Finset.Icc (14 * (m : ℤ)) (18 * (m : ℤ))
  let S₂ : Finset ℤ := Finset.Icc (12 * (m : ℤ)) (20 * (m : ℤ))
  have hN : 1 ≤ N := by omega
  have hr : 1 ≤ r := by omega
  have hdx_pos : 0 < Δx N := Δx_pos hN
  have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hhor : horizon N r = 1 / 16 := by
    rw [horizon_def, Δx_def]; dsimp only [N, r]; push_cast; field_simp [hm0]; norm_num
  have hsbp : ∑ i ∈ S₁, testPsi (gridPt N i) * discreteQNLOp N r γ_δ e i =
      ∑ k ∈ S₂, e k * discreteQNLOp N r γ_δ (fun p ↦ testPsi (gridPt N p)) k := by
    simpa [N, r, S₁, S₂] using summation_by_parts_chi hm γ_δ e
  have hbd : ∑ k ∈ S₂, e k * discreteQNLOp N r γ_δ (fun p ↦ testPsi (gridPt N p)) k ≤
      (S₂.card : ℝ) * (8 * E) := by
    calc
      ∑ k ∈ S₂, e k * discreteQNLOp N r γ_δ (fun p ↦ testPsi (gridPt N p)) k
        ≤ ∑ k ∈ S₂, |e k * discreteQNLOp N r γ_δ (fun p ↦ testPsi (gridPt N p)) k| :=
          Finset.sum_le_sum fun k _ ↦ le_abs_self _
      _ ≤ ∑ _k ∈ S₂, 8 * E := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkN : k ≤ N := by simp only [S₂, Finset.mem_Icc] at hk; dsimp only [N]; omega
          have he_le : |e k| ≤ E := he k hk
          have hL_le : |discreteQNLOp N r γ_δ (fun p ↦ testPsi (gridPt N p)) k| ≤ 8 := by
            simpa [γ_δ, hhor] using abs_discreteQNLOp_testPsi_le hN hr hkN
          rw [abs_mul]
          calc
            |e k| * |discreteQNLOp N r γ_δ (fun p ↦ testPsi (gridPt N p)) k|
              ≤ E * 8 := mul_le_mul he_le hL_le (abs_nonneg _) (le_trans (abs_nonneg _) he_le)
            _ = 8 * E := by ring
      _ = (S₂.card : ℝ) * (8 * E) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard2 : Δx N * (S₂.card : ℝ) ≤ 1 := by
    have hc : (S₂.card : ℝ) = 8 * (m : ℝ) + 1 := by
      dsimp only [S₂]; rw [Int.card_Icc]
      exact_mod_cast (by omega : ((20 * (m : ℤ) + 1 - 12 * (m : ℤ)).toNat : ℤ) = 8 * (m : ℤ) + 1)
    rw [hc, Δx_def]; dsimp only [N]; push_cast; rw [inv_mul_le_iff₀ (by positivity)]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  dsimp only [N, r, γ_δ, S₁]
  rw [hsbp]
  calc
    Δx N * ∑ k ∈ S₂, e k * discreteQNLOp N r γ_δ (fun p ↦ testPsi (gridPt N p)) k
      ≤ Δx N * ((S₂.card : ℝ) * (8 * E)) := mul_le_mul_of_nonneg_left hbd hdx_pos.le
    _ = (Δx N * (S₂.card : ℝ)) * (8 * E) := by ring
    _ ≤ 1 * (8 * E) := mul_le_mul_of_nonneg_right hcard2 (by positivity)
    _ = 8 * E := one_mul _

private lemma chiBump_weighted_truncation_lower {m : ℕ} (hm : 1 ≤ m) :
    let δ : ℝ := 1 / 16
    let N : ℕ := 32 * m
    let r : ℕ := 2 * m
    let γ_δ := rescaledKernel δ constKernelProfile
    let S₁ : Finset ℤ := Finset.Icc (14 * (m : ℤ)) (18 * (m : ℤ))
    let c₂ : ℝ := (1 / 80 : ℝ) * ((1 / 16 : ℝ) * (1 / 32 : ℝ) ^ 8)
    c₂ * Δx N ≤
      Δx N * ∑ i ∈ S₁, testPsi (gridPt N i) *
        (discreteQNLOp N r γ_δ (fun k ↦ chiBump (gridPt N k)) i -
          nonlocalOp δ γ_δ chiBump (gridPt N i)) := by
  let δ : ℝ := 1 / 16
  let N : ℕ := 32 * m
  let r : ℕ := 2 * m
  let γ_δ := rescaledKernel δ constKernelProfile
  let S₁ : Finset ℤ := Finset.Icc (14 * (m : ℤ)) (18 * (m : ℤ))
  have hdx_pos : 0 < Δx N := Δx_pos (by omega)
  have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hterm_ge : ∀ i ∈ S₁,
      testPsi (gridPt N i) * ((1 / 80 : ℝ) * Δx N) ≤
        testPsi (gridPt N i) *
          (discreteQNLOp N r γ_δ (fun k ↦ chiBump (gridPt N k)) i -
            nonlocalOp δ γ_δ chiBump (gridPt N i)) := fun i hi ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (testPsi_nonneg _)
    have hgrid_mem' : gridPt N i ∈ Icc (-9 / 16 : ℝ) (-7 / 16) := by
      simp only [S₁, Finset.mem_Icc] at hi
      have hp1 : (-18 * (m : ℝ)) * Δx N ≤ ((i - N : ℤ) : ℝ) * Δx N :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by dsimp only [N]; omega : -18 * (m : ℤ) ≤ i - N)) hdx_pos.le
      have hp2 : ((i - N : ℤ) : ℝ) * Δx N ≤ (-14 * (m : ℝ)) * Δx N :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by dsimp only [N]; omega : i - N ≤ -14 * (m : ℤ))) hdx_pos.le
      have hv1 : (-18 * (m : ℝ)) * Δx N = -9 / 16 := by
        rw [Δx_def]; dsimp only [N]; push_cast; field_simp [hm0]; norm_num
      have hv2 : (-14 * (m : ℝ)) * Δx N = -7 / 16 := by
        rw [Δx_def]; dsimp only [N]; push_cast; field_simp [hm0]; norm_num
      rw [gridPt_apply]; exact ⟨by linarith, by linarith⟩
    have hgrid_mem : gridPt (16 * (2 * m)) i ∈ Icc (-9 / 16 : ℝ) (-7 / 16) := by
      simpa [N, show 16 * (2 * m) = 32 * m by ring] using hgrid_mem'
    simpa [N, r, δ, γ_δ, show 16 * (2 * m) = 32 * m by ring] using
      nonlocal_chiBump_truncation_lower (k := 2 * m) (by omega) hgrid_mem
  have hsum_ge := Finset.sum_le_sum hterm_ge
  rw [← Finset.sum_mul] at hsum_ge
  dsimp only
  calc
    (1 / 80 : ℝ) * ((1 / 16 : ℝ) * (1 / 32 : ℝ) ^ 8) * Δx N
      = (1 / 80 : ℝ) * Δx N * ((1 / 16 : ℝ) * (1 / 32 : ℝ) ^ 8) := by ring
    _ ≤ (1 / 80 : ℝ) * Δx N * (Δx N * ∑ i ∈ S₁, testPsi (gridPt N i)) :=
        mul_le_mul_of_nonneg_left (chiBump_weighted_mass_lower hm) (by positivity)
    _ = Δx N * ((∑ i ∈ S₁, testPsi (gridPt N i)) * ((1 / 80 : ℝ) * Δx N)) := by ring
    _ ≤ Δx N * ∑ i ∈ S₁, testPsi (gridPt N i) *
          (discreteQNLOp N r γ_δ (fun k ↦ chiBump (gridPt N k)) i -
            nonlocalOp δ γ_δ chiBump (gridPt N i)) :=
        mul_le_mul_of_nonneg_left hsum_ge hdx_pos.le

/-- Global `Ω(Δx)` convergence lower bound on `C^3` stationary solution `chiBump`:
for every constant `C > 0` there exist admissible grid parameters `(N, r, N_T)` with
`horizon N r = 1 / 16` and `Δt / Δx^2 ≤ 1 / 4` such that every discrete solution `u_disc` incurs
global maximum error strictly exceeding `T · C · (Δx^2 + Δt)`. -/
theorem erratum_global_o_dx2_failure :
    let δ : ℝ := 1 / 16
    let T : ℝ := 1
    let γ_δ := rescaledKernel δ constKernelProfile
    let u : ℝ → ℝ → ℝ := fun x _ ↦ chiBump x
    let f : ℝ → ℝ → ℝ := fun x _ ↦ -qnlOp δ γ_δ chiBump x
    IsQNLSolution δ T γ_δ u f chiBump ∧
      ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T) ∧
      nonlocalOp δ γ_δ chiBump 0 = transitionalOp δ γ_δ chiBump 0 ∧
      (∀ C : ℝ, 0 < C →
        ∃ (N r N_T : ℕ),
          1 ≤ N ∧ 1 ≤ r ∧ r ≤ N ∧ 1 ≤ N_T ∧ horizon N r = δ ∧
          Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4 ∧
          (∃ u_disc : ℤ → ℕ → ℝ,
            IsDiscreteQNLSolution N r N_T T γ_δ u_disc
              (fun k n ↦ f (gridPt N k) (timePt T N_T n))
              (fun k ↦ if k ∈ interiorIdx N then chiBump (gridPt N k) else 0)
              (fun _ _ ↦ 0)) ∧
          (∀ {u_disc : ℤ → ℕ → ℝ},
            IsDiscreteQNLSolution N r N_T T γ_δ u_disc
              (fun k n ↦ f (gridPt N k) (timePt T N_T n))
              (fun k ↦ if k ∈ interiorIdx N then chiBump (gridPt N k) else 0)
              (fun _ _ ↦ 0) →
            ∃ n ≤ N_T, ∃ i ∈ totalIdx N r,
              T * C * ((Δx N) ^ 2 + Δt T N_T) <
                |u (gridPt N i) (timePt T N_T n) - u_disc i n|)) := by
  dsimp only
  obtain ⟨_, hu_sol, hu_cd, hmatch, _⟩ := intendedDomain_satisfies_isQNLSolution_convergence
  refine ⟨hu_sol, hu_cd, hmatch, fun C hC ↦ ?_⟩
  let δ : ℝ := 1 / 16
  let T : ℝ := 1
  let γ_δ := rescaledKernel δ constKernelProfile
  let u : ℝ → ℝ → ℝ := fun x _ ↦ chiBump x
  let f : ℝ → ℝ → ℝ := fun x _ ↦ -qnlOp δ γ_δ chiBump x
  let c₂ : ℝ := (1 / 80 : ℝ) * ((1 / 16 : ℝ) * (1 / 32 : ℝ) ^ 8)
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  let m : ℕ := Nat.ceil ((45 * C) / (128 * c₂)) + 1
  have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm_gt : (45 * C) / (128 * c₂) < (m : ℝ) := by
    have hle : (45 * C) / (128 * c₂) ≤ (Nat.ceil ((45 * C) / (128 * c₂)) : ℝ) := Nat.le_ceil _
    have hlt : (Nat.ceil ((45 * C) / (128 * c₂)) : ℝ) < (m : ℝ) := by
      exact_mod_cast Nat.lt_succ_self _
    linarith
  let N : ℕ := 32 * m
  let r : ℕ := 2 * m
  let N_T : ℕ := 4096 * m ^ 2
  have hN : 1 ≤ N := by omega
  have hr : 1 ≤ r := by omega
  have hrN : r ≤ N := by omega
  have hNT : 1 ≤ N_T := Nat.mul_pos (by decide) (pow_pos hm 2)
  have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hhor : horizon N r = δ := by
    rw [horizon_def, Δx_def]; dsimp only [N, r, δ]; push_cast; field_simp [hm0]; norm_num
  have hcfl : Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4 := by
    rw [Δt_def, Δx_def]; dsimp only [T, N_T, N]; push_cast; field_simp [hm0]; norm_num
  have hex : ∃ u_disc : ℤ → ℕ → ℝ,
      IsDiscreteQNLSolution N r N_T T γ_δ u_disc
        (fun k n ↦ f (gridPt N k) (timePt T N_T n))
        (fun k ↦ if k ∈ interiorIdx N then chiBump (gridPt N k) else 0)
        (fun _ _ ↦ 0) :=
    exists_isDiscreteQNLSolution (by norm_num [T]) hNT γ_δ _ _ _ fun i hi ↦ by
      have hnot : i ∉ interiorIdx N :=
        Finset.disjoint_right.mp (disjoint_interiorIdx_bdryIdx N r) hi
      simp [hnot]
  refine ⟨N, r, N_T, hN, hr, hrN, hNT, hhor, hcfl, hex, fun {u_disc} hu_disc ↦ ?_⟩
  by_contra hle_all
  push Not at hle_all
  let E : ℝ := T * C * ((Δx N) ^ 2 + Δt T N_T)
  let S₁ : Finset ℤ := Finset.Icc (14 * (m : ℤ)) (18 * (m : ℤ))
  let S₂ : Finset ℤ := Finset.Icc (12 * (m : ℤ)) (20 * (m : ℤ))
  let e : ℤ → ℕ → ℝ := fun k n ↦ chiBump (gridPt N k) - u_disc k n
  let Φ : ℕ → ℝ := fun n ↦ Δx N * ∑ i ∈ S₁, testPsi (gridPt N i) * e i n
  have hdx_pos : 0 < Δx N := Δx_pos hN
  have hdt_pos : 0 < Δt T N_T := Δt_pos (by norm_num [T]) hNT
  have hE_nn : 0 ≤ E :=
    mul_nonneg (mul_nonneg (by norm_num [T]) hC.le) (add_nonneg (sq_nonneg _) hdt_pos.le)
  have hS₁_int : ∀ i ∈ S₁, i ∈ interiorIdx N := fun i hi ↦ by
    simp only [S₁, Finset.mem_Icc] at hi
    exact (mem_interiorIdx N i).mpr ⟨by omega, by dsimp only [N]; omega⟩
  have hS₂_tot : ∀ k ∈ S₂, k ∈ totalIdx N r := fun k hk ↦ by
    simp only [S₂, Finset.mem_Icc] at hk
    exact interiorIdx_subset_totalIdx N r
      ((mem_interiorIdx N k).mpr ⟨by omega, by dsimp only [N]; omega⟩)
  have hΦ0 : Φ 0 = 0 := by
    dsimp only [Φ]
    suffices h : ∑ i ∈ S₁, testPsi (gridPt N i) * e i 0 = 0 by rw [h, mul_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_int := hS₁_int i hi
    have hic := hu_disc.ic i (interiorIdx_subset_totalIdx N r hi_int)
    dsimp only [e]; rw [hic, ite_eq_left_iff.mpr fun h ↦ absurd hi_int h, sub_self, mul_zero]
  have hΦ_abs_le : |Φ N_T| ≤ E := by
    dsimp only [Φ]; rw [abs_mul, abs_of_pos hdx_pos]
    have hsum_le : |∑ i ∈ S₁, testPsi (gridPt N i) * e i N_T| ≤ (S₁.card : ℝ) * E := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
      have he_le : |e i N_T| ≤ E :=
        hle_all N_T le_rfl i (interiorIdx_subset_totalIdx N r (hS₁_int i hi))
      rw [abs_mul, abs_of_nonneg (testPsi_nonneg _)]
      exact (mul_le_mul (testPsi_le_one _) he_le (abs_nonneg _) zero_le_one).trans_eq (one_mul E)
    have hcard : Δx N * (S₁.card : ℝ) ≤ 1 := by
      have hc : (S₁.card : ℝ) = 4 * (m : ℝ) + 1 := by
        dsimp only [S₁]; rw [Int.card_Icc]
        exact_mod_cast (by omega : ((18 * (m : ℤ) + 1 - 14 * (m : ℤ)).toNat : ℤ) = 4 * (m : ℤ) + 1)
      rw [hc, Δx_def]; dsimp only [N]; push_cast; rw [inv_mul_le_iff₀ (by positivity)]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc
      Δx N * |∑ i ∈ S₁, testPsi (gridPt N i) * e i N_T|
        ≤ Δx N * ((S₁.card : ℝ) * E) := mul_le_mul_of_nonneg_left hsum_le hdx_pos.le
      _ = (Δx N * (S₁.card : ℝ)) * E := by ring
      _ ≤ 1 * E := mul_le_mul_of_nonneg_right hcard hE_nn
      _ = E := one_mul E
  have hstep : ∀ n < N_T, Φ (n + 1) - Φ n ≤ Δt T N_T * (8 * E - c₂ * Δx N) := fun n hn ↦ by
    have hdiff_sum := chiBump_weighted_error_diff (T := T) hm (by norm_num [T]) hNT (n := n)
      fun i hi ↦ by
        have hs := hu_disc.step i (hS₁_int i hi) n hn
        dsimp only [N, r, δ, γ_δ, f] at hs ⊢
        rwa [sub_eq_add_neg]
    have hfirst_le :=
      chiBump_weighted_sbp_upper hm hE_nn fun k hk ↦ hle_all n hn.le k (hS₂_tot k hk)
    have hsec_ge := chiBump_weighted_truncation_lower hm
    change Φ (n + 1) - Φ n = _ at hdiff_sum
    rw [hdiff_sum]; nlinarith [hdt_pos]
  have hNT_le : Φ N_T ≤ 8 * E - c₂ * Δx N := by
    rw [show Φ N_T = ∑ n ∈ Finset.range N_T, (Φ (n + 1) - Φ n) by
      rw [Finset.sum_range_sub Φ N_T, hΦ0, sub_zero] ]
    calc
      ∑ n ∈ Finset.range N_T, (Φ (n + 1) - Φ n)
        ≤ ∑ _n ∈ Finset.range N_T, Δt T N_T * (8 * E - c₂ * Δx N) :=
          Finset.sum_le_sum fun n hn ↦ hstep n (Finset.mem_range.mp hn)
      _ = (N_T : ℝ) * Δt T N_T * (8 * E - c₂ * Δx N) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ = 8 * E - c₂ * Δx N := by
          rw [Δt_def]; have hNT0 : (N_T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNT).ne'
          dsimp only [T]; field_simp [hNT0]
  have hcomb : c₂ * Δx N ≤ 9 * E := by
    have hlo : -E ≤ Φ N_T := (abs_le.mp hΦ_abs_le).1
    linarith
  have hcontr : 9 * E < c₂ * Δx N := by
    have hdt_eq : Δt T N_T = (1 / 4) * (Δx N) ^ 2 := by
      rw [Δt_def, Δx_def]; dsimp only [T, N_T, N]; push_cast; field_simp [hm0]; norm_num
    rw [show 9 * E = ((45 * C) / 4 * Δx N) * Δx N by dsimp only [E, T]; rw [hdt_eq]; ring]
    refine mul_lt_mul_of_pos_right ?_ hdx_pos
    rw [Δx_def]; dsimp only [N]; push_cast; rw [← sub_pos]
    rw [show c₂ - (45 * C) / 4 * (32 * (m : ℝ))⁻¹ =
        (128 * c₂ * (m : ℝ) - 45 * C) / (128 * (m : ℝ)) by field_simp [hm0]; ring]
    have hmul_gt : 45 * C < 128 * c₂ * (m : ℝ) := by
      have h := mul_lt_mul_of_pos_left hm_gt (by positivity : (0 : ℝ) < 128 * c₂)
      rwa [mul_div_cancel₀ _ (by positivity)] at h
    exact div_pos (sub_pos.mpr hmul_gt) (by positivity)
  linarith

end GlobalOrderFailure

end Papers.arxiv_2105_00601

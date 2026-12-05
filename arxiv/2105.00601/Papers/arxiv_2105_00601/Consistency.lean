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
public import Papers.arxiv_2105_00601.TaylorQuotients

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consistency Analysis of the QNL Finite-Difference Scheme

Formalization of Section 3 (``, Theorem ``,
`\eqref{consistency_error}`–`\eqref{TError}`) of Amanda Gute and Xingjie Helen Li,
*Maximum Principle Preserving Finite Difference Scheme for 1-D Nonlocal-to-Local Diffusion Problems*
(`arXiv:2105.00601`, 2021-05-02 snapshot):

- **Regionwise Spatial Consistency (`O(Δx)`)**:
  - `nonlocalOp_spatial_consistency`: `O(Δx)` spatial error in the nonlocal region (`i ≤ N`).
  - `transitionalOp_spatial_consistency` and `transitionalOpSec4_spatial_consistency`: `O(Δx)`
    spatial error in the transitional region (`N < i ≤ N + r`) for both `discreteQNLOp` and
    `discreteQNLOpSec4`.
  - `localOp_spatial_consistency`: `O(Δx)` spatial error in the local region (`N + r < i`).
- **Full Space-Time Consistency (`O(Δt (Δx + Δt))`)**:
  - `qnl_consistency` and `qnlSec4_consistency`: uniform `O(Δt (Δx + Δt))` single-step consistency
    (with constant `C_δ` independent of `Δx` and `Δt`) over all `i ∈ interiorIdx N` for solutions
    with `u ∈ C^3([-1 - δ, 1] × [0, T])`, continuous-at-`0` forcing `f`, and interface-aligned
    continuous operator `qnlOpNonlocalInterface`.
  - `qnl_consistency_of_isQNLSolution_ne` and `qnlSec4_consistency_of_isQNLSolution_ne`:
    the same `O(Δt (Δx + Δt))` estimate for unmodified `IsQNLSolution` away from the interface
    (`i ≠ N`).

## Main declarations

- `Papers.arxiv_2105_00601.nonlocalOp_spatial_consistency`,
  `Papers.arxiv_2105_00601.transitionalOp_spatial_consistency`,
  `Papers.arxiv_2105_00601.transitionalOpSec4_spatial_consistency`,
  `Papers.arxiv_2105_00601.localOp_spatial_consistency`.
- `Papers.arxiv_2105_00601.qnl_consistency`, `Papers.arxiv_2105_00601.qnlSec4_consistency`,
  `Papers.arxiv_2105_00601.qnl_consistency_of_isQNLSolution_ne`,
  `Papers.arxiv_2105_00601.qnlSec4_consistency_of_isQNLSolution_ne`.

## Source correspondence

- Section 3 (``, `\eqref{consistency_error}`–`\eqref{TError}`,
  lines 233–467): `nonlocalOp_spatial_consistency`, `transitionalOp_spatial_consistency`,
  `transitionalOpSec4_spatial_consistency`, `localOp_spatial_consistency`, `qnl_consistency`,
  `qnlSec4_consistency`, `qnl_consistency_of_isQNLSolution_ne`.

## Formalization Notes

- Theorem `` (line 236) states `u ∈ C^2([-1 - δ, 1] × [0, T])`, which
  is insufficient for `O(Δt (Δx + Δt))` spatial consistency in the local and nonlocal regions;
  repaired here using `u ∈ C^3([-1 - δ, 1] × [0, T])` (and continuity of `f(x, ·)` at `t = 0`).
- Line 365 claims `O(Δt) O(Δx)^2 + O(Δt^2)` in the nonlocal region, whereas evaluating the
  difference quotient at `s = j Δx` incurs an `O(Δx)` first-order spatial error for fixed `δ > 0`.
- `\eqref{QNL_op}` (lines 162, 166) assigns `x = 0` to `transitionalOp` while Section 3 (line 291)
  and `discreteQNLOp` assign `i = N` (`x_N = 0`) to `nonlocalOp`; `qnl_consistency` repairs this
  with `qnlOpNonlocalInterface` (`x ≤ 0`), and `qnl_consistency_of_isQNLSolution_ne` establishes the
  unmodified `IsQNLSolution` bound for all `i ≠ N`.
-/

@[expose] public section

namespace Papers.arxiv_2105_00601

open MeasureTheory Set
open scoped Interval

/-! ### 1. Regionwise Spatial Consistency Estimates (`O(Δx)`) -/

section SpatialConsistency

private lemma sum_Icc_succ_eq_sum_Ico'' {α : Type*} [AddCommMonoid α] (m n : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc (m + 1) n, f j = ∑ k ∈ Finset.Ico m n, f (k + 1) := by
  refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_Ico]; omega
  · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
  · intro k hk; simp only [Finset.mem_Ico] at hk; exact ⟨k + 1, by simp [hk.1, hk.2], by omega⟩
  · intro j hj; simp only [Finset.mem_Icc] at hj; exact congrArg f (by omega)

private lemma sum_Icc_integral_subintervals {f : ℝ → ℝ} {N m n : ℕ} (hmn : m ≤ n)
    (hint : IntervalIntegrable f volume ((m : ℝ) * Δx N) ((n : ℝ) * Δx N)) :
    ∑ j ∈ Finset.Icc (m + 1) n,
        ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N), f s =
      ∫ s in ((m : ℝ) * Δx N)..((n : ℝ) * Δx N), f s := by
  rw [sum_Icc_succ_eq_sum_Ico'']
  have hcongr : ∑ k ∈ Finset.Ico m n,
      ∫ s in (((k + 1 - 1 : ℕ) : ℝ) * Δx N)..(((k + 1 : ℕ) : ℝ) * Δx N), f s =
      ∑ k ∈ Finset.Ico m n, ∫ s in ((k : ℝ) * Δx N)..(((k + 1 : ℕ) : ℝ) * Δx N), f s :=
    Finset.sum_congr rfl fun k _ ↦ by simp
  rw [hcongr]
  refine intervalIntegral.sum_integral_adjacent_intervals_Ico hmn (a := fun k ↦ (k : ℝ) * Δx N) ?_
  intro k hk
  refine hint.mono_set ?_
  rw [uIcc_of_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Δx_nonneg N)),
    uIcc_of_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (Δx_nonneg N))]
  exact Icc_subset_Icc (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.1) (Δx_nonneg N))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.2) (Δx_nonneg N))

private lemma gridPt_add_nat_eq (N : ℕ) (i : ℤ) (j : ℕ) :
    gridPt N (i + (j : ℤ)) = gridPt N i + (j : ℝ) * Δx N := by
  simp only [gridPt_apply]; push_cast; ring

private lemma gridPt_sub_nat_eq (N : ℕ) (i : ℤ) (j : ℕ) :
    gridPt N (i - (j : ℤ)) = gridPt N i - (j : ℝ) * Δx N := by
  simp only [gridPt_apply]; push_cast; ring

private lemma gridPt_add_int_eq (N : ℕ) (i d : ℤ) :
    gridPt N (i + d) = gridPt N i + (d : ℝ) * Δx N := by
  simp only [gridPt_apply]; push_cast; ring

private lemma gridPt_add_one_eq (N : ℕ) (i : ℤ) :
    gridPt N (i + 1) = gridPt N i + Δx N := by
  simpa using gridPt_add_int_eq N i 1

private lemma gridPt_sub_one_eq (N : ℕ) (i : ℤ) :
    gridPt N (i - 1) = gridPt N i - Δx N := by
  simpa [sub_eq_add_neg] using gridPt_add_int_eq N i (-1)

private lemma gridPt_add_sub_one_nat_eq (N : ℕ) (i : ℤ) {j : ℕ} (hj : 1 ≤ j) :
    gridPt N (i + (j : ℤ) - 1) = gridPt N i + ((j - 1 : ℕ) : ℝ) * Δx N := by
  simp only [gridPt_apply]; rw [Nat.cast_sub hj, Nat.cast_one]; push_cast; ring

private lemma gridPt_sub_add_one_nat_eq (N : ℕ) (i : ℤ) {j : ℕ} (hj : 1 ≤ j) :
    gridPt N (i - (j : ℤ) + 1) = gridPt N i - ((j - 1 : ℕ) : ℝ) * Δx N := by
  simp only [gridPt_apply]; rw [Nat.cast_sub hj, Nat.cast_one]; push_cast; ring

private lemma gridPt_mem_Icc_of_totalIdx {N r : ℕ} (hN : 1 ≤ N) {k : ℤ}
    (hk : k ∈ totalIdx N r) :
    gridPt N k ∈ Icc (-1 - horizon N r) 1 := by
  rw [totalIdx_eq_Icc hN r, Finset.mem_Icc] at hk
  have hdx := Δx_nonneg N
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [gridPt_apply, horizon_def]
  constructor
  · have h1 : (-(N : ℝ) - r : ℝ) ≤ (k - N : ℤ) := by
      have : -(N : ℤ) - r ≤ k - N := by omega
      exact_mod_cast this
    have h2 : (-(N : ℝ) - r) * Δx N = -1 - (r : ℝ) * Δx N := by
      rw [Δx_def]; field_simp [hN0]
    linarith [mul_le_mul_of_nonneg_right h1 hdx]
  · have h1 : ((k - N : ℤ) : ℝ) ≤ N := by exact_mod_cast (by omega : k - N ≤ N)
    have h2 : (N : ℝ) * Δx N = 1 := by rw [Δx_def]; field_simp [hN0]
    linarith [mul_le_mul_of_nonneg_right h1 hdx]

private lemma gridPt_mem_Ioo_dom {N r : ℕ} (hN : 1 ≤ N) {i : ℤ} (hi : i ∈ interiorIdx N) :
    gridPt N i ∈ Ioo (-1 - horizon N r) 1 := by
  simp only [mem_interiorIdx] at hi
  have hδ : 0 ≤ horizon N r := horizon_nonneg N r
  have hdx : 0 < Δx N := Δx_pos hN
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [gridPt_apply]
  have h1 : (-(N : ℝ) : ℝ) < (i - N : ℤ) := by exact_mod_cast (by omega : -(N : ℤ) < i - N)
  have h2 : ((i - N : ℤ) : ℝ) < N := by exact_mod_cast (by omega : i - N < N)
  have hlt : -1 < ((i - N : ℤ) : ℝ) * Δx N := by
    have : -(N : ℝ) * Δx N = -1 := by rw [Δx_def]; field_simp [hN0]
    linarith [mul_lt_mul_of_pos_right h1 hdx]
  have hrt : ((i - N : ℤ) : ℝ) * Δx N < 1 := by
    have : (N : ℝ) * Δx N = 1 := by rw [Δx_def]; field_simp [hN0]
    linarith [mul_lt_mul_of_pos_right h2 hdx]
  exact ⟨by linarith, hrt⟩

private lemma deriv_eq_of_mem_Ioo {g g₁ : ℝ → ℝ} {a b x : ℝ}
    (hd₁ : ∀ y ∈ Icc a b, HasDerivWithinAt g (g₁ y) (Icc a b) y)
    (hx : x ∈ Ioo a b) : deriv g x = g₁ x :=
  ((hd₁ x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv

private lemma iteratedDeriv2_eq_of_mem_Ioo {g g₁ g₂ : ℝ → ℝ} {a b x : ℝ}
    (hd₁ : ∀ y ∈ Icc a b, HasDerivWithinAt g (g₁ y) (Icc a b) y)
    (hd₂ : ∀ y ∈ Icc a b, HasDerivWithinAt g₁ (g₂ y) (Icc a b) y)
    (hx : x ∈ Ioo a b) : iteratedDeriv 2 g x = g₂ x := by
  have h2eq : (2 : ℕ) = 1 + 1 := rfl
  rw [h2eq, iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv g =ᶠ[nhds x] g₁ :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ deriv_eq_of_mem_Ioo hd₁ hy
  exact (((hd₂ x (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).congr_of_eventuallyEq hev).deriv

private lemma abs_integral_le_of_pointwise_mul {f g h : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hh : IntervalIntegrable h volume a b)
    (hpt : ∀ s ∈ Icc a b, |f s - g s| ≤ C * h s) :
    |(∫ s in a..b, f s) - ∫ s in a..b, g s| ≤ C * ∫ s in a..b, h s := by
  rw [← intervalIntegral.integral_sub hf hg]
  have hmono : ∫ s in a..b, |f s - g s| ≤ ∫ s in a..b, C * h s :=
    intervalIntegral.integral_mono_on hab (hf.sub hg).abs (hh.const_mul C) hpt
  have hni := intervalIntegral.norm_integral_le_integral_norm
    (E := ℝ) (f := fun s ↦ f s - g s) (μ := volume) hab
  rw [Real.norm_eq_abs] at hni
  have hni' : |∫ s in a..b, (f s - g s)| ≤ ∫ s in a..b, |f s - g s| := by
    simpa only [Real.norm_eq_abs] using hni
  calc
    |∫ s in a..b, (f s - g s)| ≤ ∫ s in a..b, |f s - g s| := hni'
    _ ≤ ∫ s in a..b, C * h s := hmono
    _ = C * ∫ s in a..b, h s := intervalIntegral.integral_const_mul C _

/-- **Nonlocal Region Spatial Consistency (`O(Δx)`)**:
for `i ∈ interiorIdx N` with `i ≤ N` and `r ≤ N`, `discreteQNLOp` approximates `nonlocalOp`
within `(1 / 3) * M₃ * Δx N`. -/
theorem nonlocalOp_spatial_consistency {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (hrN : r ≤ N)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {g g₁ g₂ g₃ : ℝ → ℝ} {M₂ M₃ : ℝ} (hM₃ : 0 ≤ M₃)
    (hcg : ContinuousOn g (Icc (-1 - horizon N r) 1))
    (hcg₁ : ContinuousOn g₁ (Icc (-1 - horizon N r) 1))
    (hcg₂ : ContinuousOn g₂ (Icc (-1 - horizon N r) 1))
    (hd₁ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g (g₁ y) (Icc (-1 - horizon N r) 1) y)
    (hd₂ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g₁ (g₂ y) (Icc (-1 - horizon N r) 1) y)
    (hd₃ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g₂ (g₃ y) (Icc (-1 - horizon N r) 1) y)
    (hbd₂ : ∀ y ∈ Icc (-1 - horizon N r) 1, |g₂ y| ≤ M₂)
    (hbd₃ : ∀ y ∈ Icc (-1 - horizon N r) 1, |g₃ y| ≤ M₃)
    {i : ℤ} (hi : i ∈ interiorIdx N) (hiN : i ≤ N) :
    |discreteQNLOp N r (rescaledKernel (horizon N r) γ) (fun k ↦ g (gridPt N k)) i -
        nonlocalOp (horizon N r) (rescaledKernel (horizon N r) γ) g (gridPt N i)| ≤
      (1 / 3 : ℝ) * M₃ * Δx N := by
  let δ := horizon N r
  let γ_δ := rescaledKernel δ γ
  let x := gridPt N i
  have hδ : 0 < δ := horizon_pos hN hr
  have hdx : 0 < Δx N := Δx_pos hN
  have hx_mem := gridPt_mem_Icc_of_totalIdx hN (interiorIdx_subset_totalIdx N r hi)
  have hxp_mem : x + δ ∈ Icc (-1 - δ) 1 := by
    have h1 : x + δ = gridPt N (i + (r : ℤ)) := by
      dsimp only [x, δ]; rw [horizon_def, gridPt_add_nat_eq]
    rw [h1]
    exact gridPt_mem_Icc_of_totalIdx hN (by
      rw [totalIdx_eq_Icc hN r, Finset.mem_Icc]
      simp only [mem_interiorIdx] at hi; omega)
  have hxm_mem : x - δ ∈ Icc (-1 - δ) 1 := by
    have h1 : x - δ = gridPt N (i - (r : ℤ)) := by
      dsimp only [x, δ]; rw [horizon_def, gridPt_sub_nat_eq]
    rw [h1]
    exact gridPt_mem_Icc_of_totalIdx hN (by
      rw [totalIdx_eq_Icc hN r, Finset.mem_Icc]
      simp only [mem_interiorIdx] at hi; omega)
  have hnl_eq := nonlocalOp_eq_zero_to_horizon hδ hγ hcg hcg₁ hd₁ hd₂ hbd₂
    hx_mem hxp_mem hxm_mem
  have hint_full := intervalIntegrable_nonlocal_symm hδ hγ hcg hcg₁ hd₁ hd₂ hbd₂
    hx_mem hxp_mem hxm_mem
  have hint_split : ∑ j ∈ Finset.Icc 1 r,
      ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
        (g (x + s) - 2 * g x + g (x - s)) * γ_δ s = nonlocalOp δ γ_δ g x := by
    rw [hnl_eq]
    have hint' : IntervalIntegrable
        (fun s ↦ (g (x + s) - 2 * g x + g (x - s)) * γ_δ s)
        volume (((0 : ℕ) : ℝ) * Δx N) ((r : ℝ) * Δx N) := by
      dsimp only [δ, γ_δ, x]
      rw [Nat.cast_zero, zero_mul, ← horizon_def]
      exact hint_full
    have hsum := sum_Icc_integral_subintervals (Nat.zero_le r) hint'
    dsimp only [δ, γ_δ, x] at hsum ⊢
    rwa [Nat.cast_zero, zero_mul, ← horizon_def] at hsum
  rw [discreteQNLOp_of_le N r γ_δ _ hiN, ← hint_split, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.Icc 1 r,
      |(g (gridPt N (i + (j : ℤ))) - 2 * g x + g (gridPt N (i - (j : ℤ)))) /
          ((j : ℝ) * Δx N) ^ 2 * weight2 N γ_δ j -
        ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
          (g (x + s) - 2 * g x + g (x - s)) * γ_δ s| ≤
        (1 / 3 : ℝ) * M₃ * Δx N * weight2 N γ_δ j := by
    intro j hj
    have hj_mem := Finset.mem_Icc.mp hj
    let a_j := ((j - 1 : ℕ) : ℝ) * Δx N
    let b_j := (j : ℝ) * Δx N
    have hab_j : a_j ≤ b_j := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1) hdx.le
    have hb_pos : 0 < b_j := mul_pos (by exact_mod_cast hj_mem.1) hdx
    have hb_δ : b_j ≤ δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj_mem.2) hdx.le
    let q_j := (g (x + b_j) - 2 * g x + g (x - b_j)) / b_j ^ 2
    have hxp_j : x + b_j ∈ Icc (-1 - δ) 1 := by
      have h1 : x + b_j = gridPt N (i + (j : ℤ)) := by
        dsimp only [x, b_j]; rw [gridPt_add_nat_eq]
      rw [h1]
      exact gridPt_mem_Icc_of_totalIdx hN (add_mem_totalIdx_of_nonlocal hrN hi hiN hj)
    have hxm_j : x - b_j ∈ Icc (-1 - δ) 1 := by
      have h1 : x - b_j = gridPt N (i - (j : ℤ)) := by
        dsimp only [x, b_j]; rw [gridPt_sub_nat_eq]
      rw [h1]
      exact gridPt_mem_Icc_of_totalIdx hN (sub_mem_totalIdx_of_nonlocal hi hj)
    have hrew : (g (gridPt N (i + (j : ℤ))) - 2 * g x + g (gridPt N (i - (j : ℤ)))) /
          ((j : ℝ) * Δx N) ^ 2 * weight2 N γ_δ j = q_j * weight2 N γ_δ j := by
      dsimp only [q_j, x, b_j]
      rw [gridPt_add_nat_eq, gridPt_sub_nat_eq]
    have hdisc_int : q_j * weight2 N γ_δ j = ∫ s in a_j..b_j, q_j * (s ^ 2 * γ_δ s) := by
      rw [weight2_def, intervalIntegral.integral_const_mul]
    have hint_sub : IntervalIntegrable (fun s ↦ (g (x + s) - 2 * g x + g (x - s)) * γ_δ s)
        volume a_j b_j := by
      refine hint_full.mono_set ?_
      rw [uIcc_of_le hab_j, uIcc_of_le hδ.le]
      exact Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg _) hdx.le) hb_δ
    have hint_sq : IntervalIntegrable (fun s ↦ s ^ 2 * γ_δ s) volume a_j b_j :=
      intervalIntegrable_sq_mul_rescaledKernel hγ hδ (mul_nonneg (Nat.cast_nonneg _) hdx.le)
        hab_j hb_δ
    rw [hrew, hdisc_int]
    have hbd := abs_integral_le_of_pointwise_mul hab_j (hint_sq.const_mul q_j) hint_sub hint_sq
      (C := (1 / 3 : ℝ) * M₃ * Δx N) fun s hs ↦ ?_
    · dsimp only [a_j, b_j] at hbd ⊢
      rw [← weight2_def] at hbd
      exact hbd
    · have hker_nn := rescaledKernel_nonneg hγ hδ.le s
      rcases eq_or_lt_of_le ((mul_nonneg (Nat.cast_nonneg _) hdx.le).trans hs.1) with rfl | hs_pos
      · have h0 : g (x + 0) - 2 * g x + g (x - 0) = 0 := by simp; ring
        rw [zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, h0, zero_mul, sub_self, abs_zero]
        positivity
      · have hs_le_δ : s ≤ δ := hs.2.trans hb_δ
        have hxp_s : x + s ∈ Icc (-1 - δ) 1 :=
          ⟨by linarith [hx_mem.1, hs_pos], by linarith [hxp_mem.2, hs_le_δ]⟩
        have hxm_s : x - s ∈ Icc (-1 - δ) 1 :=
          ⟨by linarith [hxm_mem.1, hs_le_δ], by linarith [hx_mem.2, hs_pos]⟩
        have hquot := abs_second_diff_quot_sub_le hb_pos hs_pos hcg hcg₁ hcg₂
          hd₁ hd₂ hd₃ hbd₃ hx_mem hxp_j hxm_j hxp_s hxm_s
        have hdist : |b_j - s| ≤ Δx N := by
          have hb_sub_a : b_j - a_j = Δx N := by
            dsimp only [a_j, b_j]; rw [Nat.cast_sub hj_mem.1, Nat.cast_one]; ring
          rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1]
        have hq_bd : |q_j - (g (x + s) - 2 * g x + g (x - s)) / s ^ 2| ≤
            (1 / 3 : ℝ) * M₃ * Δx N :=
          hquot.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
        have hfact : q_j * (s ^ 2 * γ_δ s) - (g (x + s) - 2 * g x + g (x - s)) * γ_δ s =
            (q_j - (g (x + s) - 2 * g x + g (x - s)) / s ^ 2) * (s ^ 2 * γ_δ s) := by
          field_simp [hs_pos.ne']
        have hsq_nn : 0 ≤ s ^ 2 * γ_δ s := mul_nonneg (sq_nonneg s) hker_nn
        rw [hfact, abs_mul, abs_of_nonneg hsq_nn]
        exact mul_le_mul_of_nonneg_right hq_bd hsq_nn
  calc
    |∑ j ∈ Finset.Icc 1 r,
        ((g (gridPt N (i + (j : ℤ))) - 2 * g x + g (gridPt N (i - (j : ℤ)))) /
            ((j : ℝ) * Δx N) ^ 2 * weight2 N γ_δ j -
          ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
            (g (x + s) - 2 * g x + g (x - s)) * γ_δ s)| ≤
        ∑ j ∈ Finset.Icc 1 r,
          |(g (gridPt N (i + (j : ℤ))) - 2 * g x + g (gridPt N (i - (j : ℤ)))) /
              ((j : ℝ) * Δx N) ^ 2 * weight2 N γ_δ j -
            ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
              (g (x + s) - 2 * g x + g (x - s)) * γ_δ s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 r, (1 / 3 : ℝ) * M₃ * Δx N * weight2 N γ_δ j := Finset.sum_le_sum hterm
    _ = (1 / 3 : ℝ) * M₃ * Δx N := by
        rw [← Finset.mul_sum, sum_weight2_eq_one hγ hN hr, mul_one]

/-- **Local Region Spatial Consistency (`O(Δx)`)**:
for `i ∈ interiorIdx N` with `N + r < i`, `discreteQNLOp` approximates
`iteratedDeriv 2 g (gridPt N i)` within `(1 / 3) * M₃ * Δx N`. -/
theorem localOp_spatial_consistency {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    {γ_δ : ℝ → ℝ} {g g₁ g₂ g₃ : ℝ → ℝ} {M₃ : ℝ}
    (hcg : ContinuousOn g (Icc (-1 - horizon N r) 1))
    (hcg₁ : ContinuousOn g₁ (Icc (-1 - horizon N r) 1))
    (hcg₂ : ContinuousOn g₂ (Icc (-1 - horizon N r) 1))
    (hd₁ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g (g₁ y) (Icc (-1 - horizon N r) 1) y)
    (hd₂ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g₁ (g₂ y) (Icc (-1 - horizon N r) 1) y)
    (hd₃ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g₂ (g₃ y) (Icc (-1 - horizon N r) 1) y)
    (hbd₃ : ∀ y ∈ Icc (-1 - horizon N r) 1, |g₃ y| ≤ M₃)
    {i : ℤ} (hi : i ∈ interiorIdx N) (hi_gt : (N : ℤ) + r < i) :
    |discreteQNLOp N r γ_δ (fun k ↦ g (gridPt N k)) i -
        iteratedDeriv 2 g (gridPt N i)| ≤
      (1 / 3 : ℝ) * M₃ * Δx N := by
  let x := gridPt N i
  have hdx : 0 < Δx N := Δx_pos hN
  have hx_mem := gridPt_mem_Icc_of_totalIdx hN (interiorIdx_subset_totalIdx N r hi)
  have hx_ioo := gridPt_mem_Ioo_dom (r := r) hN hi
  have hxp_mem : x + Δx N ∈ Icc (-1 - horizon N r) 1 := by
    have h1 : x + Δx N = gridPt N (i + 1) := by dsimp only [x]; rw [gridPt_add_one_eq]
    rw [h1]
    exact gridPt_mem_Icc_of_totalIdx hN (add_one_mem_totalIdx_of_interior (r := r) hr hi)
  have hxm_mem : x - Δx N ∈ Icc (-1 - horizon N r) 1 := by
    have h1 : x - Δx N = gridPt N (i - 1) := by dsimp only [x]; rw [gridPt_sub_one_eq]
    rw [h1]
    exact gridPt_mem_Icc_of_totalIdx hN (sub_one_mem_totalIdx_of_interior (r := r) hr hi)
  rw [discreteQNLOp_of_gt N r γ_δ _ hi_gt, iteratedDeriv2_eq_of_mem_Ioo hd₁ hd₂ hx_ioo]
  rw [gridPt_add_one_eq, gridPt_sub_one_eq]
  exact abs_second_diff_sub_deriv2_le hdx hcg hcg₁ hcg₂ hd₁ hd₂ hd₃ hbd₃ hx_mem hxp_mem hxm_mem

private lemma transitional_local_terms_err {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {g g₁ g₂ g₃ : ℝ → ℝ} {M₂ M₃ : ℝ} (hM₂ : 0 ≤ M₂)
    (hcg : ContinuousOn g (Icc (-1 - horizon N r) 1))
    (hcg₁ : ContinuousOn g₁ (Icc (-1 - horizon N r) 1))
    (hcg₂ : ContinuousOn g₂ (Icc (-1 - horizon N r) 1))
    (hd₁ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g (g₁ y) (Icc (-1 - horizon N r) 1) y)
    (hd₂ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g₁ (g₂ y) (Icc (-1 - horizon N r) 1) y)
    (hd₃ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g₂ (g₃ y) (Icc (-1 - horizon N r) 1) y)
    (hbd₂ : ∀ y ∈ Icc (-1 - horizon N r) 1, |g₂ y| ≤ M₂)
    (hbd₃ : ∀ y ∈ Icc (-1 - horizon N r) 1, |g₃ y| ≤ M₃)
    {i : ℤ} (hi : i ∈ interiorIdx N) (hi1 : (N : ℤ) < i) (hi2 : i ≤ (N : ℤ) + r) :
    |(∫ s in (gridPt N i)..(horizon N r), s * rescaledKernel (horizon N r) γ s) *
          ((g (gridPt N (i + 1)) - g (gridPt N i)) / Δx N - deriv g (gridPt N i)) +
        ((∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * rescaledKernel (horizon N r) γ s) +
            gridPt N i *
              ∫ s in (gridPt N i)..(horizon N r), s * rescaledKernel (horizon N r) γ s) *
          ((g (gridPt N (i + 1)) - 2 * g (gridPt N i) + g (gridPt N (i - 1))) / (Δx N) ^ 2 -
            iteratedDeriv 2 g (gridPt N i))| ≤
      ((1 / 2 : ℝ) * M₂ * (∫ s in (0 : ℝ)..(horizon N r), s * rescaledKernel (horizon N r) γ s) +
        (1 / 3 : ℝ) * M₃) * Δx N := by
  let x := gridPt N i
  let δ := horizon N r
  let γ_δ := rescaledKernel δ γ
  have hx_mem := gridPt_mem_Icc_of_totalIdx hN (interiorIdx_subset_totalIdx N r hi)
  have hx_ioo := gridPt_mem_Ioo_dom (r := r) hN hi
  have hx0 : 0 ≤ x := gridPt_nonneg_of_le hi1.le
  have hxδ : x ≤ δ := gridPt_le_horizon_of_le hi2
  have hδ : 0 < δ := horizon_pos hN hr
  have hdx : 0 < Δx N := Δx_pos hN
  have hxp_mem : x + Δx N ∈ Icc (-1 - δ) 1 := by
    have h1 : x + Δx N = gridPt N (i + 1) := by dsimp only [x]; rw [gridPt_add_one_eq]
    rw [h1]
    exact gridPt_mem_Icc_of_totalIdx hN (add_one_mem_totalIdx_of_interior (r := r) hr hi)
  have hxm_mem : x - Δx N ∈ Icc (-1 - δ) 1 := by
    have h1 : x - Δx N = gridPt N (i - 1) := by dsimp only [x]; rw [gridPt_sub_one_eq]
    rw [h1]
    exact gridPt_mem_Icc_of_totalIdx hN (sub_one_mem_totalIdx_of_interior (r := r) hr hi)
  have hI1_nn : 0 ≤ ∫ s in x..δ, s * γ_δ s :=
    intervalIntegral.integral_nonneg hxδ fun s hs ↦
      mul_nonneg (hx0.trans hs.1) (rescaledKernel_nonneg hγ hδ.le s)
  have hI1_le : ∫ s in x..δ, s * γ_δ s ≤ ∫ s in (0 : ℝ)..δ, s * γ_δ s := by
    have hsplit : (∫ s in (0 : ℝ)..x, s * γ_δ s) + ∫ s in x..δ, s * γ_δ s =
        ∫ s in (0 : ℝ)..δ, s * γ_δ s :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_mul_rescaledKernel hγ hδ le_rfl hx0 hxδ)
        (intervalIntegrable_mul_rescaledKernel hγ hδ hx0 hxδ le_rfl)
    have h0x : 0 ≤ ∫ s in (0 : ℝ)..x, s * γ_δ s :=
      intervalIntegral.integral_nonneg hx0 fun s hs ↦
        mul_nonneg hs.1 (rescaledKernel_nonneg hγ hδ.le s)
    linarith
  have hI2_nn : 0 ≤ (∫ s in (0 : ℝ)..x, s ^ 2 * γ_δ s) + x * ∫ s in x..δ, s * γ_δ s :=
    add_nonneg (intervalIntegral.integral_nonneg hx0 fun s _ ↦
      mul_nonneg (sq_nonneg s) (rescaledKernel_nonneg hγ hδ.le s)) (mul_nonneg hx0 hI1_nn)
  have hI2_le : (∫ s in (0 : ℝ)..x, s ^ 2 * γ_δ s) + x * ∫ s in x..δ, s * γ_δ s ≤ 1 := by
    have hmono : x * ∫ s in x..δ, s * γ_δ s ≤ ∫ s in x..δ, s ^ 2 * γ_δ s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hxδ
        ((intervalIntegrable_mul_rescaledKernel hγ hδ hx0 hxδ le_rfl).const_mul x)
        (intervalIntegrable_sq_mul_rescaledKernel hγ hδ hx0 hxδ le_rfl) fun s hs ↦ ?_
      have hsnn : 0 ≤ s := hx0.trans hs.1
      have hker := rescaledKernel_nonneg hγ hδ.le s
      calc
        x * (s * γ_δ s) ≤ s * (s * γ_δ s) :=
          mul_le_mul_of_nonneg_right hs.1 (mul_nonneg hsnn hker)
        _ = s ^ 2 * γ_δ s := by ring
    have hsum1 : (∫ s in (0 : ℝ)..x, s ^ 2 * γ_δ s) + ∫ s in x..δ, s ^ 2 * γ_δ s = 1 := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sq_mul_rescaledKernel hγ hδ le_rfl hx0 hxδ)
        (intervalIntegrable_sq_mul_rescaledKernel hγ hδ hx0 hxδ le_rfl),
        integral_zero_horizon_sq_mul_rescaledKernel hγ hδ]
    linarith
  have hd1_err : |(g (gridPt N (i + 1)) - g x) / Δx N - deriv g x| ≤
      (1 / 2 : ℝ) * M₂ * Δx N := by
    rw [deriv_eq_of_mem_Ioo hd₁ hx_ioo]
    have hrew : (g (gridPt N (i + 1)) - g x) / Δx N = (g (x + Δx N) - g x) / Δx N := by
      dsimp only [x]; rw [gridPt_add_one_eq]
    rw [hrew]
    exact abs_forward_diff_sub_deriv_le hdx hcg hcg₁ hd₁ hd₂ hbd₂ hx_mem hxp_mem
  have hd2_err : |(g (gridPt N (i + 1)) - 2 * g x + g (gridPt N (i - 1))) / (Δx N) ^ 2 -
      iteratedDeriv 2 g x| ≤ (1 / 3 : ℝ) * M₃ * Δx N := by
    rw [iteratedDeriv2_eq_of_mem_Ioo hd₁ hd₂ hx_ioo]
    have hrew : (g (gridPt N (i + 1)) - 2 * g x + g (gridPt N (i - 1))) / (Δx N) ^ 2 =
        (g (x + Δx N) - 2 * g x + g (x - Δx N)) / (Δx N) ^ 2 := by
      dsimp only [x]; rw [gridPt_add_one_eq, gridPt_sub_one_eq]
    rw [hrew]
    exact abs_second_diff_sub_deriv2_le hdx hcg hcg₁ hcg₂ hd₁ hd₂ hd₃ hbd₃ hx_mem hxp_mem hxm_mem
  have h1 : |(∫ s in x..δ, s * γ_δ s) * ((g (gridPt N (i + 1)) - g x) / Δx N - deriv g x)| ≤
      (1 / 2 : ℝ) * M₂ * (∫ s in (0 : ℝ)..δ, s * γ_δ s) * Δx N := by
    rw [abs_mul, abs_of_nonneg hI1_nn]
    calc
      (∫ s in x..δ, s * γ_δ s) * |(g (gridPt N (i + 1)) - g x) / Δx N - deriv g x| ≤
          (∫ s in x..δ, s * γ_δ s) * ((1 / 2 : ℝ) * M₂ * Δx N) :=
        mul_le_mul_of_nonneg_left hd1_err hI1_nn
      _ ≤ (∫ s in (0 : ℝ)..δ, s * γ_δ s) * ((1 / 2 : ℝ) * M₂ * Δx N) :=
        mul_le_mul_of_nonneg_right hI1_le (by positivity)
      _ = (1 / 2 : ℝ) * M₂ * (∫ s in (0 : ℝ)..δ, s * γ_δ s) * Δx N := by ring
  have h2 : |((∫ s in (0 : ℝ)..x, s ^ 2 * γ_δ s) + x * ∫ s in x..δ, s * γ_δ s) *
      ((g (gridPt N (i + 1)) - 2 * g x + g (gridPt N (i - 1))) / (Δx N) ^ 2 -
        iteratedDeriv 2 g x)| ≤ (1 / 3 : ℝ) * M₃ * Δx N := by
    rw [abs_mul, abs_of_nonneg hI2_nn]
    calc
      ((∫ s in (0 : ℝ)..x, s ^ 2 * γ_δ s) + x * ∫ s in x..δ, s * γ_δ s) *
          |(g (gridPt N (i + 1)) - 2 * g x + g (gridPt N (i - 1))) / (Δx N) ^ 2 -
            iteratedDeriv 2 g x| ≤
          1 * ((1 / 3 : ℝ) * M₃ * Δx N) :=
        mul_le_mul hI2_le hd2_err (abs_nonneg _) zero_le_one
      _ = (1 / 3 : ℝ) * M₃ * Δx N := one_mul _
  dsimp only [δ, γ_δ, x] at h1 h2 ⊢
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ (1 / 2 : ℝ) * M₂ * (∫ s in (0 : ℝ)..horizon N r, s * rescaledKernel (horizon N r) γ s) *
          Δx N + (1 / 3 : ℝ) * M₃ * Δx N := add_le_add h1 h2
    _ = ((1 / 2 : ℝ) * M₂ * (∫ s in (0 : ℝ)..horizon N r, s * rescaledKernel (horizon N r) γ s) +
          (1 / 3 : ℝ) * M₃) * Δx N := by ring

private lemma sum_weight1_transitional_le {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {i : ℤ} (hi1 : (N : ℤ) < i) (hi2 : i ≤ (N : ℤ) + r) :
    ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
        weight1 N (rescaledKernel (horizon N r) γ) j ≤
      ∫ s in (0 : ℝ)..(horizon N r), s * rescaledKernel (horizon N r) γ s := by
  let δ := horizon N r
  let γ_δ := rescaledKernel δ γ
  let x := gridPt N i
  have hδ : 0 < δ := horizon_pos hN hr
  have hx0 : 0 ≤ x := gridPt_nonneg_of_le hi1.le
  have hxδ : x ≤ δ := gridPt_le_horizon_of_le hi2
  rw [sum_weight1_eq_integral_gridPt_horizon hγ hN hr hi1.le hi2]
  have hsplit : (∫ s in (0 : ℝ)..x, s * γ_δ s) + ∫ s in x..δ, s * γ_δ s =
      ∫ s in (0 : ℝ)..δ, s * γ_δ s :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_rescaledKernel hγ hδ le_rfl hx0 hxδ)
      (intervalIntegrable_mul_rescaledKernel hγ hδ hx0 hxδ le_rfl)
  have h0x : 0 ≤ ∫ s in (0 : ℝ)..x, s * γ_δ s :=
    intervalIntegral.integral_nonneg hx0 fun s hs ↦
      mul_nonneg hs.1 (rescaledKernel_nonneg hγ hδ.le s)
  dsimp only [δ, γ_δ, x] at hsplit h0x
  linarith

private lemma abs_sub_left_endpoint_le_dx {N j : ℕ} (hj : 1 ≤ j) {s : ℝ}
    (hs : s ∈ Icc (((j - 1 : ℕ) : ℝ) * Δx N) ((j : ℝ) * Δx N)) :
    |((j - 1 : ℕ) : ℝ) * Δx N - s| ≤ Δx N := by
  have hdiff : (j : ℝ) * Δx N - ((j - 1 : ℕ) : ℝ) * Δx N = Δx N := by
    rw [Nat.cast_sub hj, Nat.cast_one]; ring
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1)]
  linarith [hs.2]

private lemma transitional_geom_bounds {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    {i : ℤ} (hi : i ∈ interiorIdx N) (hi1 : (N : ℤ) < i) (hi2 : i ≤ (N : ℤ) + r) :
    gridPt N i ∈ Icc (-1 - horizon N r) 1 ∧ 0 ≤ gridPt N i ∧ gridPt N i ≤ horizon N r ∧
      0 < horizon N r ∧ 0 < Δx N :=
  ⟨gridPt_mem_Icc_of_totalIdx hN (interiorIdx_subset_totalIdx N r hi),
    gridPt_nonneg_of_le hi1.le, gridPt_le_horizon_of_le hi2, horizon_pos hN hr, Δx_pos hN⟩

private lemma transitional_subinterval_bounds {N r j : ℕ} (hN : 1 ≤ N) {i : ℤ}
    (hi1 : (N : ℤ) < i) (hj : j ∈ Finset.Icc ((i - N).toNat + 1) r) :
    2 ≤ j ∧ ((j : ℝ) - 1) * Δx N = ((j - 1 : ℕ) : ℝ) * Δx N ∧
      0 < ((j - 1 : ℕ) : ℝ) * Δx N ∧ ((j - 1 : ℕ) : ℝ) * Δx N ≤ (j : ℝ) * Δx N ∧
      (j : ℝ) * Δx N ≤ horizon N r := by
  have hmem := Finset.mem_Icc.mp hj
  have hj2 : 2 ≤ j := by omega
  have ha_eq : ((j : ℝ) - 1) * Δx N = ((j - 1 : ℕ) : ℝ) * Δx N := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hdx := Δx_pos hN
  have ha_pos : 0 < ((j - 1 : ℕ) : ℝ) * Δx N :=
    mul_pos (by exact_mod_cast (by omega : 0 < j - 1)) hdx
  have hab : ((j - 1 : ℕ) : ℝ) * Δx N ≤ (j : ℝ) * Δx N :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1) hdx.le
  have hbδ : (j : ℝ) * Δx N ≤ horizon N r := by
    rw [horizon_def]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmem.2) hdx.le
  exact ⟨hj2, ha_eq, ha_pos, hab, hbδ⟩

/-- **Transitional Region Spatial Consistency for `discreteQNLOp` (`O(Δx)`)**:
for `i ∈ interiorIdx N` with `N < i ≤ N + r` and `r ≤ N`, `discreteQNLOp` approximates
`transitionalOp` within `(M₂ * (∫ s in 0..δ, s * γ_δ s) + (1 / 3) * M₃) * Δx N`. -/
theorem transitionalOp_spatial_consistency {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (hrN : r ≤ N)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {g g₁ g₂ g₃ : ℝ → ℝ} {M₂ M₃ : ℝ}
    (hM₂ : 0 ≤ M₂)
    (hcg : ContinuousOn g (Icc (-1 - horizon N r) 1))
    (hcg₁ : ContinuousOn g₁ (Icc (-1 - horizon N r) 1))
    (hcg₂ : ContinuousOn g₂ (Icc (-1 - horizon N r) 1))
    (hd₁ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g (g₁ y) (Icc (-1 - horizon N r) 1) y)
    (hd₂ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g₁ (g₂ y) (Icc (-1 - horizon N r) 1) y)
    (hd₃ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g₂ (g₃ y) (Icc (-1 - horizon N r) 1) y)
    (hbd₂ : ∀ y ∈ Icc (-1 - horizon N r) 1, |g₂ y| ≤ M₂)
    (hbd₃ : ∀ y ∈ Icc (-1 - horizon N r) 1, |g₃ y| ≤ M₃)
    {i : ℤ} (hi : i ∈ interiorIdx N) (hi1 : (N : ℤ) < i) (hi2 : i ≤ (N : ℤ) + r) :
    |discreteQNLOp N r (rescaledKernel (horizon N r) γ) (fun k ↦ g (gridPt N k)) i -
        transitionalOp (horizon N r) (rescaledKernel (horizon N r) γ) g (gridPt N i)| ≤
      (M₂ * (∫ s in (0 : ℝ)..(horizon N r), s * rescaledKernel (horizon N r) γ s) +
        (1 / 3 : ℝ) * M₃) * Δx N := by
  let δ := horizon N r
  let γ_δ := rescaledKernel δ γ
  let x := gridPt N i
  obtain ⟨hx_mem, hx0, hxδ, hδ, hdx⟩ := transitional_geom_bounds hN hr hi hi1 hi2
  have hxm_δ : x - δ ∈ Icc (-1 - δ) 1 := ⟨by linarith, by linarith⟩
  let m := (i - N).toNat
  have hm_eq : (m : ℝ) * Δx N = x := by
    dsimp only [m, x]
    rw [gridPt_apply]; congr 1; exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hi1.le)
  have hmr : m ≤ r := by dsimp only [m]; omega
  have hint_full : IntervalIntegrable (fun s ↦ γ_δ s * (g (x - s) - g x)) volume 0 δ := by
    have hxm_δ' : x + (-1 : ℝ) * δ ∈ Icc (-1 - horizon N r) 1 := by
      dsimp only [δ] at hxm_δ ⊢
      exact ⟨by linarith [hxm_δ.1], by linarith [hxm_δ.2]⟩
    have hraw := intervalIntegrable_shift_mul_rescaledKernel (σ := -1) hδ hγ hcg hcg₁ hd₁ hd₂ hbd₂
      hx_mem hxm_δ'
    exact (intervalIntegrable_congr fun s _ ↦ by
      dsimp only [x, γ_δ]; simp only [sub_eq_add_neg, neg_one_mul]; ring).mp hraw
  have hint_xδ : IntervalIntegrable (fun s ↦ γ_δ s * (g (x - s) - g x)) volume x δ := by
    refine hint_full.mono_set ?_
    rw [uIcc_of_le hxδ, uIcc_of_le hδ.le]; exact Icc_subset_Icc hx0 le_rfl
  have hsplit_int : ∑ j ∈ Finset.Icc (m + 1) r,
        ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N), γ_δ s * (g (x - s) - g x) =
      ∫ s in x..δ, γ_δ s * (g (x - s) - g x) := by
    have hint' : IntervalIntegrable (fun s ↦ γ_δ s * (g (x - s) - g x)) volume
        ((m : ℝ) * Δx N) ((r : ℝ) * Δx N) := by
      rw [hm_eq]; dsimp only [δ] at hint_xδ; rwa [← horizon_def]
    have h0 := sum_Icc_integral_subintervals hmr hint'
    rwa [hm_eq, ← horizon_def] at h0
  have hterm1 : |∑ j ∈ Finset.Icc (m + 1) r,
        (g (gridPt N (i - (j : ℤ) + 1)) - g x) / (((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j -
        ∫ s in x..δ, γ_δ s * (g (x - s) - g x)| ≤
      (1 / 2 : ℝ) * M₂ * Δx N * ∫ s in (0 : ℝ)..δ, s * γ_δ s := by
    rw [← hsplit_int, ← Finset.sum_sub_distrib]
    have hsub : ∀ j ∈ Finset.Icc (m + 1) r,
        |(g (gridPt N (i - (j : ℤ) + 1)) - g x) / (((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j -
          ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N), γ_δ s * (g (x - s) - g x)| ≤
          (1 / 2 : ℝ) * M₂ * Δx N * weight1 N γ_δ j := by
      intro j hj
      obtain ⟨hj2, ha_eq, ha_pos, hab_j, hb_δ⟩ := transitional_subinterval_bounds hN hi1 hj
      let a_j := ((j - 1 : ℕ) : ℝ) * Δx N
      let b_j := (j : ℝ) * Δx N
      let q_j := (g (x - a_j) - g x) / a_j
      have hg_eq : gridPt N (i - (j : ℤ) + 1) = x - a_j :=
        gridPt_sub_add_one_nat_eq N i (by omega : 1 ≤ j)
      have hxm_a : x - a_j ∈ Icc (-1 - δ) 1 := by
        have := gridPt_mem_Icc_of_totalIdx hN
          (sub_add_one_mem_totalIdx_of_transitional hrN hi hi1 hj)
        rwa [← hg_eq]
      have hrew : (g (gridPt N (i - (j : ℤ) + 1)) - g x) / (((j : ℝ) - 1) * Δx N) *
            weight1 N γ_δ j = q_j * weight1 N γ_δ j := by
        rw [hg_eq, ha_eq]
      have hint1 : IntervalIntegrable (fun s ↦ s * γ_δ s) volume a_j b_j :=
        intervalIntegrable_mul_rescaledKernel hγ hδ (mul_nonneg (Nat.cast_nonneg _) hdx.le)
          hab_j hb_δ
      have hint_sub : IntervalIntegrable (fun s ↦ γ_δ s * (g (x - s) - g x)) volume a_j b_j := by
        refine hint_full.mono_set ?_
        rw [uIcc_of_le hab_j, uIcc_of_le hδ.le]
        exact Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg _) hdx.le) hb_δ
      rw [hrew, weight1_def, ← intervalIntegral.integral_const_mul]
      have hbd := abs_integral_le_of_pointwise_mul hab_j (hint1.const_mul q_j) hint_sub hint1
        (C := (1 / 2 : ℝ) * M₂ * Δx N) fun s hs ↦ ?_
      · rw [← weight1_def] at hbd
        exact hbd
      · have hs_pos : 0 < s := ha_pos.trans_le hs.1
        have hs_δ : s ≤ δ := hs.2.trans hb_δ
        have hxm_s : x - s ∈ Icc (-1 - δ) 1 :=
          ⟨by linarith [hxm_δ.1, hs_δ], by linarith [hx_mem.2, hs_pos]⟩
        have hquot := abs_backward_diff_quot_sub_le ha_pos hs_pos hcg hcg₁ hd₁ hd₂ hbd₂
          hx_mem hxm_a hxm_s
        have hdist : |a_j - s| ≤ Δx N := abs_sub_left_endpoint_le_dx (by omega) hs
        have hq_bd : |q_j - (g (x - s) - g x) / s| ≤ (1 / 2 : ℝ) * M₂ * Δx N :=
          hquot.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
        have hfact : q_j * (s * γ_δ s) - γ_δ s * (g (x - s) - g x) =
            (q_j - (g (x - s) - g x) / s) * (s * γ_δ s) := by field_simp [hs_pos.ne']
        have hs_nn : 0 ≤ s * γ_δ s := mul_nonneg hs_pos.le (rescaledKernel_nonneg hγ hδ.le s)
        rw [hfact, abs_mul, abs_of_nonneg hs_nn]
        exact mul_le_mul_of_nonneg_right hq_bd hs_nn
    have hsum1_le : ∑ j ∈ Finset.Icc (m + 1) r, weight1 N γ_δ j ≤ ∫ s in (0 : ℝ)..δ, s * γ_δ s :=
      sum_weight1_transitional_le hN hr hγ hi1 hi2
    calc
      |∑ j ∈ Finset.Icc (m + 1) r,
          ((g (gridPt N (i - (j : ℤ) + 1)) - g x) / (((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j -
            ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N), γ_δ s * (g (x - s) - g x))| ≤
          ∑ j ∈ Finset.Icc (m + 1) r,
            |(g (gridPt N (i - (j : ℤ) + 1)) - g x) / (((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j -
              ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N), γ_δ s * (g (x - s) - g x)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc (m + 1) r, (1 / 2 : ℝ) * M₂ * Δx N * weight1 N γ_δ j :=
        Finset.sum_le_sum hsub
      _ = (1 / 2 : ℝ) * M₂ * Δx N * ∑ j ∈ Finset.Icc (m + 1) r, weight1 N γ_δ j := by
        rw [← Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) * M₂ * Δx N * ∫ s in (0 : ℝ)..δ, s * γ_δ s :=
        mul_le_mul_of_nonneg_left hsum1_le (by positivity)
  have hloc := transitional_local_terms_err hN hr hγ hM₂ hcg hcg₁ hcg₂ hd₁ hd₂ hd₃
    hbd₂ hbd₃ hi hi1 hi2
  rw [discreteQNLOp_transitional_eq_simplified N r γ_δ _ hi1 hi2, transitionalOp_def]
  have hrearr :
      (∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
            (g (gridPt N (i - (j : ℤ) + 1)) - g x) / (((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j +
          (∫ s in x..δ, s * γ_δ s) * ((g (gridPt N (i + 1)) - g x) / Δx N) +
          ((∫ s in (0 : ℝ)..x, s ^ 2 * γ_δ s) + x * ∫ s in x..δ, s * γ_δ s) *
            ((g (gridPt N (i + 1)) - 2 * g x + g (gridPt N (i - 1))) / (Δx N) ^ 2)) -
        ((∫ s in x..δ, γ_δ s * (g (x - s) - g x)) + (∫ s in x..δ, s * γ_δ s) * deriv g x +
          ((∫ s in (0 : ℝ)..x, s ^ 2 * γ_δ s) + x * ∫ s in x..δ, s * γ_δ s) *
            iteratedDeriv 2 g x) =
      (∑ j ∈ Finset.Icc (m + 1) r,
          (g (gridPt N (i - (j : ℤ) + 1)) - g x) / (((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j -
          ∫ s in x..δ, γ_δ s * (g (x - s) - g x)) +
        ((∫ s in x..δ, s * γ_δ s) * ((g (gridPt N (i + 1)) - g x) / Δx N - deriv g x) +
          ((∫ s in (0 : ℝ)..x, s ^ 2 * γ_δ s) + x * ∫ s in x..δ, s * γ_δ s) *
            ((g (gridPt N (i + 1)) - 2 * g x + g (gridPt N (i - 1))) / (Δx N) ^ 2 -
              iteratedDeriv 2 g x)) := by ring
  change |_ - _| ≤ _
  rw [hrearr]
  have htri := abs_add_le
    (∑ j ∈ Finset.Icc (m + 1) r,
        (g (gridPt N (i - (j : ℤ) + 1)) - g x) / (((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j -
        ∫ s in x..δ, γ_δ s * (g (x - s) - g x))
    ((∫ s in x..δ, s * γ_δ s) * ((g (gridPt N (i + 1)) - g x) / Δx N - deriv g x) +
      ((∫ s in (0 : ℝ)..x, s ^ 2 * γ_δ s) + x * ∫ s in x..δ, s * γ_δ s) *
        ((g (gridPt N (i + 1)) - 2 * g x + g (gridPt N (i - 1))) / (Δx N) ^ 2 -
          iteratedDeriv 2 g x))
  dsimp only [δ, γ_δ, x] at hterm1 htri ⊢
  calc
    _ ≤ _ := htri
    _ ≤ (1 / 2 : ℝ) * M₂ * Δx N *
          (∫ s in (0 : ℝ)..horizon N r, s * rescaledKernel (horizon N r) γ s) +
          ((1 / 2 : ℝ) * M₂ * (∫ s in (0 : ℝ)..horizon N r, s * rescaledKernel (horizon N r) γ s) +
            (1 / 3 : ℝ) * M₃) * Δx N := add_le_add hterm1 hloc
    _ = (M₂ * (∫ s in (0 : ℝ)..horizon N r, s * rescaledKernel (horizon N r) γ s) +
          (1 / 3 : ℝ) * M₃) * Δx N := by ring

private lemma transitional_sec4_symm2_err {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (hrN : r ≤ N)
    (h2r2 : 2 * r ≤ N + 2) {γ : ℝ → ℝ} (hγ : IsQNLProfile γ)
    {g g₁ g₂ g₃ : ℝ → ℝ} {M₃ : ℝ} (hM₃ : 0 ≤ M₃)
    (hcg : ContinuousOn g (Icc (-1 - horizon N r) 1))
    (hcg₁ : ContinuousOn g₁ (Icc (-1 - horizon N r) 1))
    (hcg₂ : ContinuousOn g₂ (Icc (-1 - horizon N r) 1))
    (hd₁ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g (g₁ y) (Icc (-1 - horizon N r) 1) y)
    (hd₂ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g₁ (g₂ y) (Icc (-1 - horizon N r) 1) y)
    (hd₃ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g₂ (g₃ y) (Icc (-1 - horizon N r) 1) y)
    (hbd₃ : ∀ y ∈ Icc (-1 - horizon N r) 1, |g₃ y| ≤ M₃)
    {i : ℤ} (hi : i ∈ interiorIdx N) (hi1 : (N : ℤ) < i) (hi2 : i ≤ (N : ℤ) + r)
    (hxp_δ : gridPt N i + horizon N r ∈ Icc (-1 - horizon N r) 1)
    (hint_sym2_full : IntervalIntegrable
      (fun s ↦ (1 / 2 : ℝ) * (g (gridPt N i + s) - 2 * g (gridPt N i) + g (gridPt N i - s)) *
        rescaledKernel (horizon N r) γ s) volume 0 (horizon N r)) :
    |∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
          (g (gridPt N (i + (j : ℤ) - 1)) - 2 * g (gridPt N i) +
              g (gridPt N (i - (j : ℤ) + 1))) /
            (2 * (((j : ℝ) - 1) * Δx N) ^ 2) * weight2 N (rescaledKernel (horizon N r) γ) j -
        ∫ s in (gridPt N i)..(horizon N r),
          (1 / 2 : ℝ) * (g (gridPt N i + s) - 2 * g (gridPt N i) + g (gridPt N i - s)) *
            rescaledKernel (horizon N r) γ s| ≤
      (1 / 6 : ℝ) * M₃ * Δx N := by
  let x := gridPt N i
  let δ := horizon N r
  let γ_δ := rescaledKernel δ γ
  let m := (i - N).toNat
  obtain ⟨hx_mem, hx0, hxδ, hδ, hdx⟩ := transitional_geom_bounds hN hr hi hi1 hi2
  have hm_eq : (m : ℝ) * Δx N = x := by
    dsimp only [m, x]
    rw [gridPt_apply]; congr 1; exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hi1.le)
  have hmr : m ≤ r := by dsimp only [m]; omega
  have hsum_s2 : ∑ j ∈ Finset.Icc (m + 1) r,
        ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
          (1 / 2 : ℝ) * (g (x + s) - 2 * g x + g (x - s)) * γ_δ s =
      ∫ s in x..δ, (1 / 2 : ℝ) * (g (x + s) - 2 * g x + g (x - s)) * γ_δ s := by
    have hx_s2 := hint_sym2_full.mono_set
      (by rw [uIcc_of_le hxδ, uIcc_of_le hδ.le]; exact Icc_subset_Icc hx0 le_rfl)
    have hx_s2' : IntervalIntegrable
        (fun s ↦ (1 / 2 : ℝ) * (g (x + s) - 2 * g x + g (x - s)) * γ_δ s)
        volume ((m : ℝ) * Δx N) ((r : ℝ) * Δx N) := by
      rw [hm_eq]; rwa [← horizon_def]
    have h0 := sum_Icc_integral_subintervals hmr hx_s2'
    rwa [hm_eq, ← horizon_def] at h0
  rw [← hsum_s2, ← Finset.sum_sub_distrib]
  have hsub : ∀ j ∈ Finset.Icc (m + 1) r,
      |(g (gridPt N (i + (j : ℤ) - 1)) - 2 * g x + g (gridPt N (i - (j : ℤ) + 1))) /
          (2 * (((j : ℝ) - 1) * Δx N) ^ 2) * weight2 N γ_δ j -
        ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
          (1 / 2 : ℝ) * (g (x + s) - 2 * g x + g (x - s)) * γ_δ s| ≤
        (1 / 6 : ℝ) * M₃ * Δx N * weight2 N γ_δ j := by
    intro j hj
    obtain ⟨hj2, ha_eq, ha_pos, hab_j, hb_δ⟩ := transitional_subinterval_bounds hN hi1 hj
    let a_j := ((j - 1 : ℕ) : ℝ) * Δx N
    let b_j := (j : ℝ) * Δx N
    let q_j := (g (x + a_j) - 2 * g x + g (x - a_j)) / (2 * a_j ^ 2)
    have hp_eq : gridPt N (i + (j : ℤ) - 1) = x + a_j :=
      gridPt_add_sub_one_nat_eq N i (by omega : 1 ≤ j)
    have hm_eq' : gridPt N (i - (j : ℤ) + 1) = x - a_j :=
      gridPt_sub_add_one_nat_eq N i (by omega : 1 ≤ j)
    have hxp_a : x + a_j ∈ Icc (-1 - δ) 1 := by
      have := gridPt_mem_Icc_of_totalIdx hN
        (add_sub_one_mem_totalIdx_of_transitional h2r2 hi hi1 hj)
      rwa [← hp_eq]
    have hxm_a : x - a_j ∈ Icc (-1 - δ) 1 := by
      have := gridPt_mem_Icc_of_totalIdx hN
        (sub_add_one_mem_totalIdx_of_transitional hrN hi hi1 hj)
      rwa [← hm_eq']
    have hrew : (g (gridPt N (i + (j : ℤ) - 1)) - 2 * g x + g (gridPt N (i - (j : ℤ) + 1))) /
          (2 * (((j : ℝ) - 1) * Δx N) ^ 2) * weight2 N γ_δ j = q_j * weight2 N γ_δ j := by
      rw [hp_eq, hm_eq', ha_eq]
    have hint2 : IntervalIntegrable (fun s ↦ s ^ 2 * γ_δ s) volume a_j b_j :=
      intervalIntegrable_sq_mul_rescaledKernel hγ hδ (mul_nonneg (Nat.cast_nonneg _) hdx.le)
        hab_j hb_δ
    have hint_sub : IntervalIntegrable
        (fun s ↦ (1 / 2 : ℝ) * (g (x + s) - 2 * g x + g (x - s)) * γ_δ s) volume a_j b_j := by
      refine hint_sym2_full.mono_set ?_
      rw [uIcc_of_le hab_j, uIcc_of_le hδ.le]
      exact Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg _) hdx.le) hb_δ
    rw [hrew, weight2_def, ← intervalIntegral.integral_const_mul]
    have hbd := abs_integral_le_of_pointwise_mul hab_j (hint2.const_mul q_j) hint_sub hint2
      (C := (1 / 6 : ℝ) * M₃ * Δx N) fun s hs ↦ ?_
    · rw [← weight2_def] at hbd
      exact hbd
    · have hs_pos : 0 < s := ha_pos.trans_le hs.1
      have hs_δ : s ≤ δ := hs.2.trans hb_δ
      have hxp_s : x + s ∈ Icc (-1 - δ) 1 :=
        ⟨by linarith [hx_mem.1, hs_pos], by linarith [hxp_δ.2, hs_δ]⟩
      have hxm_s : x - s ∈ Icc (-1 - δ) 1 :=
        ⟨by linarith [hx0, hs_δ], by linarith [hx_mem.2, hs_pos]⟩
      have hquot := abs_second_diff_quot_sub_le ha_pos hs_pos hcg hcg₁ hcg₂
        hd₁ hd₂ hd₃ hbd₃ hx_mem hxp_a hxm_a hxp_s hxm_s
      have hdist : |a_j - s| ≤ Δx N := abs_sub_left_endpoint_le_dx (by omega) hs
      have hq_diff : q_j - (1 / 2 : ℝ) * ((g (x + s) - 2 * g x + g (x - s)) / s ^ 2) =
          (1 / 2 : ℝ) * ((g (x + a_j) - 2 * g x + g (x - a_j)) / a_j ^ 2 -
            (g (x + s) - 2 * g x + g (x - s)) / s ^ 2) := by dsimp only [q_j]; ring
      have hq_bd : |q_j - (1 / 2 : ℝ) * ((g (x + s) - 2 * g x + g (x - s)) / s ^ 2)| ≤
          (1 / 6 : ℝ) * M₃ * Δx N := by
        rw [hq_diff, abs_mul, abs_of_nonneg (by norm_num)]
        have h1 := hquot.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
        linarith
      have hfact : q_j * (s ^ 2 * γ_δ s) -
          (1 / 2 : ℝ) * (g (x + s) - 2 * g x + g (x - s)) * γ_δ s =
          (q_j - (1 / 2 : ℝ) * ((g (x + s) - 2 * g x + g (x - s)) / s ^ 2)) *
            (s ^ 2 * γ_δ s) := by
        field_simp [hs_pos.ne']
      have hsq_nn : 0 ≤ s ^ 2 * γ_δ s :=
        mul_nonneg (sq_nonneg s) (rescaledKernel_nonneg hγ hδ.le s)
      rw [hfact, abs_mul, abs_of_nonneg hsq_nn]
      exact mul_le_mul_of_nonneg_right hq_bd hsq_nn
  have hsum_w2 : ∑ j ∈ Finset.Icc (m + 1) r, weight2 N γ_δ j ≤ 1 := by
    calc
      ∑ j ∈ Finset.Icc (m + 1) r, weight2 N γ_δ j ≤ ∑ j ∈ Finset.Icc 1 r, weight2 N γ_δ j :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
          (fun j _ _ ↦ weight2_nonneg (fun s ↦ rescaledKernel_nonneg hγ hδ.le s) N j)
      _ = 1 := sum_weight2_eq_one hγ hN hr
  calc
    |∑ j ∈ Finset.Icc (m + 1) r,
        ((g (gridPt N (i + (j : ℤ) - 1)) - 2 * g x + g (gridPt N (i - (j : ℤ) + 1))) /
            (2 * (((j : ℝ) - 1) * Δx N) ^ 2) * weight2 N γ_δ j -
          ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
            (1 / 2 : ℝ) * (g (x + s) - 2 * g x + g (x - s)) * γ_δ s)| ≤
        ∑ j ∈ Finset.Icc (m + 1) r,
          |(g (gridPt N (i + (j : ℤ) - 1)) - 2 * g x + g (gridPt N (i - (j : ℤ) + 1))) /
              (2 * (((j : ℝ) - 1) * Δx N) ^ 2) * weight2 N γ_δ j -
            ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
              (1 / 2 : ℝ) * (g (x + s) - 2 * g x + g (x - s)) * γ_δ s| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Icc (m + 1) r, (1 / 6 : ℝ) * M₃ * Δx N * weight2 N γ_δ j :=
      Finset.sum_le_sum hsub
    _ = (1 / 6 : ℝ) * M₃ * Δx N * ∑ j ∈ Finset.Icc (m + 1) r, weight2 N γ_δ j := by
      rw [← Finset.mul_sum]
    _ ≤ (1 / 6 : ℝ) * M₃ * Δx N * 1 := mul_le_mul_of_nonneg_left hsum_w2 (by positivity)
    _ = (1 / 6 : ℝ) * M₃ * Δx N := mul_one _

private lemma transitional_sec4_symm1_err {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (hrN : r ≤ N)
    (h2r2 : 2 * r ≤ N + 2) {γ : ℝ → ℝ} (hγ : IsQNLProfile γ)
    {g g₁ g₂ : ℝ → ℝ} {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hcg : ContinuousOn g (Icc (-1 - horizon N r) 1))
    (hcg₁ : ContinuousOn g₁ (Icc (-1 - horizon N r) 1))
    (hd₁ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g (g₁ y) (Icc (-1 - horizon N r) 1) y)
    (hd₂ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g₁ (g₂ y) (Icc (-1 - horizon N r) 1) y)
    (hbd₂ : ∀ y ∈ Icc (-1 - horizon N r) 1, |g₂ y| ≤ M₂)
    {i : ℤ} (hi : i ∈ interiorIdx N) (hi1 : (N : ℤ) < i) (hi2 : i ≤ (N : ℤ) + r)
    (hxp_δ : gridPt N i + horizon N r ∈ Icc (-1 - horizon N r) 1)
    (hint_sym1_full : IntervalIntegrable
      (fun s ↦ (1 / 2 : ℝ) * (g (gridPt N i + s) - g (gridPt N i - s)) *
        rescaledKernel (horizon N r) γ s) volume 0 (horizon N r)) :
    |∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
          (g (gridPt N (i + (j : ℤ) - 1)) - g (gridPt N (i - (j : ℤ) + 1))) /
            (2 * ((j : ℝ) - 1) * Δx N) * weight1 N (rescaledKernel (horizon N r) γ) j -
        ∫ s in (gridPt N i)..(horizon N r),
          (1 / 2 : ℝ) * (g (gridPt N i + s) - g (gridPt N i - s)) *
            rescaledKernel (horizon N r) γ s| ≤
      (1 / 2 : ℝ) * M₂ * Δx N *
        ∫ s in (0 : ℝ)..(horizon N r), s * rescaledKernel (horizon N r) γ s := by
  let x := gridPt N i
  let δ := horizon N r
  let γ_δ := rescaledKernel δ γ
  let m := (i - N).toNat
  obtain ⟨hx_mem, hx0, hxδ, hδ, hdx⟩ := transitional_geom_bounds hN hr hi hi1 hi2
  have hm_eq : (m : ℝ) * Δx N = x := by
    dsimp only [m, x]
    rw [gridPt_apply]; congr 1; exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hi1.le)
  have hmr : m ≤ r := by dsimp only [m]; omega
  have hsum_s1 : ∑ j ∈ Finset.Icc (m + 1) r,
        ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
          (1 / 2 : ℝ) * (g (x + s) - g (x - s)) * γ_δ s =
      ∫ s in x..δ, (1 / 2 : ℝ) * (g (x + s) - g (x - s)) * γ_δ s := by
    have hx_s1 := hint_sym1_full.mono_set
      (by rw [uIcc_of_le hxδ, uIcc_of_le hδ.le]; exact Icc_subset_Icc hx0 le_rfl)
    have hx_s1' : IntervalIntegrable
        (fun s ↦ (1 / 2 : ℝ) * (g (x + s) - g (x - s)) * γ_δ s)
        volume ((m : ℝ) * Δx N) ((r : ℝ) * Δx N) := by
      rw [hm_eq]; rwa [← horizon_def]
    have h0 := sum_Icc_integral_subintervals hmr hx_s1'
    rwa [hm_eq, ← horizon_def] at h0
  rw [← hsum_s1, ← Finset.sum_sub_distrib]
  have hsub : ∀ j ∈ Finset.Icc (m + 1) r,
      |(g (gridPt N (i + (j : ℤ) - 1)) - g (gridPt N (i - (j : ℤ) + 1))) /
          (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j -
        ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
          (1 / 2 : ℝ) * (g (x + s) - g (x - s)) * γ_δ s| ≤
        (1 / 2 : ℝ) * M₂ * Δx N * weight1 N γ_δ j := by
    intro j hj
    obtain ⟨hj2, ha_eq, ha_pos, hab_j, hb_δ⟩ := transitional_subinterval_bounds hN hi1 hj
    let a_j := ((j - 1 : ℕ) : ℝ) * Δx N
    let b_j := (j : ℝ) * Δx N
    let q_j := (g (x + a_j) - g (x - a_j)) / (2 * a_j)
    have hp_eq : gridPt N (i + (j : ℤ) - 1) = x + a_j :=
      gridPt_add_sub_one_nat_eq N i (by omega : 1 ≤ j)
    have hm_eq' : gridPt N (i - (j : ℤ) + 1) = x - a_j :=
      gridPt_sub_add_one_nat_eq N i (by omega : 1 ≤ j)
    have hxp_a : x + a_j ∈ Icc (-1 - δ) 1 := by
      have := gridPt_mem_Icc_of_totalIdx hN
        (add_sub_one_mem_totalIdx_of_transitional h2r2 hi hi1 hj)
      rwa [← hp_eq]
    have hxm_a : x - a_j ∈ Icc (-1 - δ) 1 := by
      have := gridPt_mem_Icc_of_totalIdx hN
        (sub_add_one_mem_totalIdx_of_transitional hrN hi hi1 hj)
      rwa [← hm_eq']
    have hrew : (g (gridPt N (i + (j : ℤ) - 1)) - g (gridPt N (i - (j : ℤ) + 1))) /
          (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j = q_j * weight1 N γ_δ j := by
      rw [hp_eq, hm_eq', mul_assoc, ha_eq]
    have hint1 : IntervalIntegrable (fun s ↦ s * γ_δ s) volume a_j b_j :=
      intervalIntegrable_mul_rescaledKernel hγ hδ (mul_nonneg (Nat.cast_nonneg _) hdx.le)
        hab_j hb_δ
    have hint_sub : IntervalIntegrable
        (fun s ↦ (1 / 2 : ℝ) * (g (x + s) - g (x - s)) * γ_δ s) volume a_j b_j := by
      refine hint_sym1_full.mono_set ?_
      rw [uIcc_of_le hab_j, uIcc_of_le hδ.le]
      exact Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg _) hdx.le) hb_δ
    rw [hrew, weight1_def, ← intervalIntegral.integral_const_mul]
    have hbd := abs_integral_le_of_pointwise_mul hab_j (hint1.const_mul q_j) hint_sub hint1
      (C := (1 / 2 : ℝ) * M₂ * Δx N) fun s hs ↦ ?_
    · rw [← weight1_def] at hbd
      exact hbd
    · have hs_pos : 0 < s := ha_pos.trans_le hs.1
      have hs_δ : s ≤ δ := hs.2.trans hb_δ
      have hxp_s : x + s ∈ Icc (-1 - δ) 1 :=
        ⟨by linarith [hx_mem.1, hs_pos], by linarith [hxp_δ.2, hs_δ]⟩
      have hxm_s : x - s ∈ Icc (-1 - δ) 1 :=
        ⟨by linarith [hx0, hs_δ], by linarith [hx_mem.2, hs_pos]⟩
      have hquot := abs_symm_first_diff_quot_sub_le ha_pos hs_pos hcg hcg₁ hd₁ hd₂ hbd₂
        hx_mem hxp_a hxm_a hxp_s hxm_s
      have hdist : |a_j - s| ≤ Δx N := abs_sub_left_endpoint_le_dx (by omega) hs
      have hq_bd : |q_j - (g (x + s) - g (x - s)) / (2 * s)| ≤ (1 / 2 : ℝ) * M₂ * Δx N :=
        hquot.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
      have hfact : q_j * (s * γ_δ s) - (1 / 2 : ℝ) * (g (x + s) - g (x - s)) * γ_δ s =
          (q_j - (g (x + s) - g (x - s)) / (2 * s)) * (s * γ_δ s) := by
        field_simp [hs_pos.ne']
      have hs_nn : 0 ≤ s * γ_δ s := mul_nonneg hs_pos.le (rescaledKernel_nonneg hγ hδ.le s)
      rw [hfact, abs_mul, abs_of_nonneg hs_nn]
      exact mul_le_mul_of_nonneg_right hq_bd hs_nn
  have hsum1_le : ∑ j ∈ Finset.Icc (m + 1) r, weight1 N γ_δ j ≤ ∫ s in (0 : ℝ)..δ, s * γ_δ s :=
    sum_weight1_transitional_le hN hr hγ hi1 hi2
  calc
    |∑ j ∈ Finset.Icc (m + 1) r,
        ((g (gridPt N (i + (j : ℤ) - 1)) - g (gridPt N (i - (j : ℤ) + 1))) /
            (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j -
          ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
            (1 / 2 : ℝ) * (g (x + s) - g (x - s)) * γ_δ s)| ≤
        ∑ j ∈ Finset.Icc (m + 1) r,
          |(g (gridPt N (i + (j : ℤ) - 1)) - g (gridPt N (i - (j : ℤ) + 1))) /
              (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j -
            ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N),
              (1 / 2 : ℝ) * (g (x + s) - g (x - s)) * γ_δ s| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Icc (m + 1) r, (1 / 2 : ℝ) * M₂ * Δx N * weight1 N γ_δ j :=
      Finset.sum_le_sum hsub
    _ = (1 / 2 : ℝ) * M₂ * Δx N * ∑ j ∈ Finset.Icc (m + 1) r, weight1 N γ_δ j := by
      rw [← Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) * M₂ * Δx N * ∫ s in (0 : ℝ)..δ, s * γ_δ s :=
      mul_le_mul_of_nonneg_left hsum1_le (by positivity)

/-- **Transitional Region Spatial Consistency for `discreteQNLOpSec4` (`O(Δx)`)**:
for `i ∈ interiorIdx N` with `N < i ≤ N + r` and `2 * r ≤ N + 1`, `discreteQNLOpSec4`
approximates `transitionalOp` within `(M₂ * (∫ s in 0..δ, s * γ_δ s) + (1 / 2) * M₃) * Δx N`. -/
theorem transitionalOpSec4_spatial_consistency {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (h2r : 2 * r ≤ N + 1) {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {g g₁ g₂ g₃ : ℝ → ℝ} {M₂ M₃ : ℝ}
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hcg : ContinuousOn g (Icc (-1 - horizon N r) 1))
    (hcg₁ : ContinuousOn g₁ (Icc (-1 - horizon N r) 1))
    (hcg₂ : ContinuousOn g₂ (Icc (-1 - horizon N r) 1))
    (hd₁ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g (g₁ y) (Icc (-1 - horizon N r) 1) y)
    (hd₂ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g₁ (g₂ y) (Icc (-1 - horizon N r) 1) y)
    (hd₃ : ∀ y ∈ Icc (-1 - horizon N r) 1,
      HasDerivWithinAt g₂ (g₃ y) (Icc (-1 - horizon N r) 1) y)
    (hbd₂ : ∀ y ∈ Icc (-1 - horizon N r) 1, |g₂ y| ≤ M₂)
    (hbd₃ : ∀ y ∈ Icc (-1 - horizon N r) 1, |g₃ y| ≤ M₃)
    {i : ℤ} (hi : i ∈ interiorIdx N) (hi1 : (N : ℤ) < i) (hi2 : i ≤ (N : ℤ) + r) :
    |discreteQNLOpSec4 N r (rescaledKernel (horizon N r) γ) (fun k ↦ g (gridPt N k)) i -
        transitionalOp (horizon N r) (rescaledKernel (horizon N r) γ) g (gridPt N i)| ≤
      (M₂ * (∫ s in (0 : ℝ)..(horizon N r), s * rescaledKernel (horizon N r) γ s) +
        (1 / 2 : ℝ) * M₃) * Δx N := by
  let δ := horizon N r
  let γ_δ := rescaledKernel δ γ
  let x := gridPt N i
  have hrN : r ≤ N := by omega
  have h2r2 : 2 * r ≤ N + 2 := by omega
  obtain ⟨hx_mem, hx0, hxδ, hδ, hdx⟩ := transitional_geom_bounds hN hr hi hi1 hi2
  have hloc := transitional_local_terms_err hN hr hγ hM₂ hcg hcg₁ hcg₂ hd₁ hd₂ hd₃
    hbd₂ hbd₃ hi hi1 hi2
  have hI1_nn : 0 ≤ ∫ s in (0 : ℝ)..δ, s * γ_δ s :=
    intervalIntegral.integral_nonneg hδ.le fun s hs ↦
      mul_nonneg hs.1 (rescaledKernel_nonneg hγ hδ.le s)
  rw [discreteQNLOpSec4_of_gt_of_le N r γ_δ _ hi1 hi2, transitionalOp_def]
  dsimp only
  rcases eq_or_lt_of_le hi2 with rfl | hi_lt
  · have hS_empty : Finset.Icc ((((N : ℤ) + r) - N).toNat + 1) r = ∅ := by
      rw [Finset.Icc_eq_empty_iff]; omega
    have hx_eq_δ : gridPt N ((N : ℤ) + r) = horizon N r := gridPt_add_nat_eq_horizon N r
    dsimp only [δ, γ_δ] at hloc ⊢
    simp only [hS_empty, Finset.sum_empty, sub_self, zero_add, hx_eq_δ,
      intervalIntegral.integral_same]
    have hloc' := hloc
    simp only [hx_eq_δ, intervalIntegral.integral_same] at hloc'
    calc
      |_ - _| = |0 * ((g (gridPt N ((N : ℤ) + r + 1)) - g (horizon N r)) / Δx N -
            deriv g (horizon N r)) +
          ((∫ s in (0 : ℝ)..horizon N r, s ^ 2 * rescaledKernel (horizon N r) γ s) +
              horizon N r * 0) *
            ((g (gridPt N ((N : ℤ) + r + 1)) - 2 * g (horizon N r) +
                g (gridPt N ((N : ℤ) + r - 1))) / (Δx N) ^ 2 -
              iteratedDeriv 2 g (horizon N r))| := by
        congr 1; ring
      _ ≤ ((1 / 2 : ℝ) * M₂ *
            (∫ s in (0 : ℝ)..horizon N r, s * rescaledKernel (horizon N r) γ s) +
            (1 / 3 : ℝ) * M₃) * Δx N := hloc'
      _ ≤ (M₂ * (∫ s in (0 : ℝ)..horizon N r, s * rescaledKernel (horizon N r) γ s) +
            (1 / 2 : ℝ) * M₃) * Δx N := by
        dsimp only [δ, γ_δ] at hI1_nn
        have hmul_nn :
            0 ≤ M₂ * ∫ s in (0 : ℝ)..horizon N r, s * rescaledKernel (horizon N r) γ s :=
          mul_nonneg hM₂ hI1_nn
        refine mul_le_mul_of_nonneg_right (add_le_add ?_ (by linarith)) hdx.le
        rw [mul_assoc]; linarith
  · have hxp_δ : x + δ ∈ Icc (-1 - δ) 1 := by
      have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      have h2r_le : ((i - N + r : ℤ) : ℝ) ≤ N := by exact_mod_cast (by omega : i - N + r ≤ N)
      have hhi : x + δ ≤ 1 := by
        have h1 : x + δ = ((i - N + r : ℤ) : ℝ) * Δx N := by
          simp only [x, δ, gridPt_apply, horizon_def]; push_cast; ring
        have h2 : (N : ℝ) * Δx N = 1 := by rw [Δx_def]; field_simp [hN0]
        linarith [mul_le_mul_of_nonneg_right h2r_le hdx.le]
      exact ⟨by linarith, hhi⟩
    have hxm_δ : x - δ ∈ Icc (-1 - δ) 1 := ⟨by linarith, by linarith⟩
    have hint_p : IntervalIntegrable (fun s ↦ (g (x + s) - g x) * γ_δ s) volume 0 δ := by
      have hxp_δ' : x + (1 : ℝ) * δ ∈ Icc (-1 - horizon N r) 1 := by
        dsimp only [δ] at hxp_δ ⊢
        exact ⟨by linarith [hxp_δ.1], by linarith [hxp_δ.2]⟩
      have hraw := intervalIntegrable_shift_mul_rescaledKernel (σ := 1) hδ hγ hcg hcg₁ hd₁ hd₂
        hbd₂ hx_mem hxp_δ'
      exact (intervalIntegrable_congr fun s _ ↦ by
        dsimp only [x, δ, γ_δ]; simp only [one_mul]).mp hraw
    have hint_m : IntervalIntegrable (fun s ↦ (g (x - s) - g x) * γ_δ s) volume 0 δ := by
      have hxm_δ' : x + (-1 : ℝ) * δ ∈ Icc (-1 - horizon N r) 1 := by
        dsimp only [δ] at hxm_δ ⊢
        exact ⟨by linarith [hxm_δ.1], by linarith [hxm_δ.2]⟩
      have hraw := intervalIntegrable_shift_mul_rescaledKernel (σ := -1) hδ hγ hcg hcg₁ hd₁ hd₂
        hbd₂ hx_mem hxm_δ'
      exact (intervalIntegrable_congr fun s _ ↦ by
        dsimp only [x, δ, γ_δ]; simp only [sub_eq_add_neg, neg_one_mul]).mp hraw
    have hint_sym2_full :
        IntervalIntegrable (fun s ↦ (1 / 2 : ℝ) * (g (x + s) - 2 * g x + g (x - s)) * γ_δ s)
          volume 0 δ :=
      (intervalIntegrable_congr fun s _ ↦ by ring).mp ((hint_p.add hint_m).const_mul (1 / 2 : ℝ))
    have hint_sym1_full :
        IntervalIntegrable (fun s ↦ (1 / 2 : ℝ) * (g (x + s) - g (x - s)) * γ_δ s) volume 0 δ :=
      (intervalIntegrable_congr fun s _ ↦ by ring).mp ((hint_p.sub hint_m).const_mul (1 / 2 : ℝ))
    have hsplit_eq : ∫ s in x..δ, γ_δ s * (g (x - s) - g x) =
        (∫ s in x..δ, (1 / 2 : ℝ) * (g (x + s) - 2 * g x + g (x - s)) * γ_δ s) -
          ∫ s in x..δ, (1 / 2 : ℝ) * (g (x + s) - g (x - s)) * γ_δ s := by
      have hx_s2 := hint_sym2_full.mono_set
        (by rw [uIcc_of_le hxδ, uIcc_of_le hδ.le]; exact Icc_subset_Icc hx0 le_rfl)
      have hx_s1 := hint_sym1_full.mono_set
        (by rw [uIcc_of_le hxδ, uIcc_of_le hδ.le]; exact Icc_subset_Icc hx0 le_rfl)
      rw [← intervalIntegral.integral_sub hx_s2 hx_s1]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_; ring
    have herr_s2 := transitional_sec4_symm2_err hN hr hrN h2r2 hγ hM₃ hcg hcg₁ hcg₂
      hd₁ hd₂ hd₃ hbd₃ hi hi1 hi2 hxp_δ hint_sym2_full
    have herr_s1 := transitional_sec4_symm1_err hN hr hrN h2r2 hγ hM₂ hcg hcg₁
      hd₁ hd₂ hbd₂ hi hi1 hi2 hxp_δ hint_sym1_full
    dsimp only [x, δ, γ_δ] at hsplit_eq
    rw [hsplit_eq]
    let m := (i - N).toNat
    have hrearr :
        (∑ j ∈ Finset.Icc (m + 1) r,
              (g (gridPt N (i + (j : ℤ) - 1)) - 2 * g x + g (gridPt N (i - (j : ℤ) + 1))) /
                (2 * (((j : ℝ) - 1) * Δx N) ^ 2) * weight2 N γ_δ j -
            ∑ j ∈ Finset.Icc (m + 1) r,
              (g (gridPt N (i + (j : ℤ) - 1)) - g (gridPt N (i - (j : ℤ) + 1))) /
                (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j +
            (∫ s in x..δ, s * γ_δ s) * ((g (gridPt N (i + 1)) - g x) / Δx N) +
            ((∫ s in (0 : ℝ)..x, s ^ 2 * γ_δ s) + x * ∫ s in x..δ, s * γ_δ s) *
              ((g (gridPt N (i + 1)) - 2 * g x + g (gridPt N (i - 1))) / (Δx N) ^ 2)) -
          (((∫ s in x..δ, (1 / 2 : ℝ) * (g (x + s) - 2 * g x + g (x - s)) * γ_δ s) -
              ∫ s in x..δ, (1 / 2 : ℝ) * (g (x + s) - g (x - s)) * γ_δ s) +
            (∫ s in x..δ, s * γ_δ s) * deriv g x +
            ((∫ s in (0 : ℝ)..x, s ^ 2 * γ_δ s) + x * ∫ s in x..δ, s * γ_δ s) *
              iteratedDeriv 2 g x) =
        (∑ j ∈ Finset.Icc (m + 1) r,
            (g (gridPt N (i + (j : ℤ) - 1)) - 2 * g x + g (gridPt N (i - (j : ℤ) + 1))) /
              (2 * (((j : ℝ) - 1) * Δx N) ^ 2) * weight2 N γ_δ j -
            ∫ s in x..δ, (1 / 2 : ℝ) * (g (x + s) - 2 * g x + g (x - s)) * γ_δ s) -
          (∑ j ∈ Finset.Icc (m + 1) r,
            (g (gridPt N (i + (j : ℤ) - 1)) - g (gridPt N (i - (j : ℤ) + 1))) /
              (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j -
            ∫ s in x..δ, (1 / 2 : ℝ) * (g (x + s) - g (x - s)) * γ_δ s) +
          ((∫ s in x..δ, s * γ_δ s) * ((g (gridPt N (i + 1)) - g x) / Δx N - deriv g x) +
            ((∫ s in (0 : ℝ)..x, s ^ 2 * γ_δ s) + x * ∫ s in x..δ, s * γ_δ s) *
              ((g (gridPt N (i + 1)) - 2 * g x + g (gridPt N (i - 1))) / (Δx N) ^ 2 -
                iteratedDeriv 2 g x)) := by ring
    change |_ - _| ≤ _
    dsimp only [δ, γ_δ, x] at hrearr ⊢
    rw [hrearr]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    exact (add_le_add (add_le_add herr_s2 herr_s1) hloc).trans_eq (by ring)

end SpatialConsistency

/-! ### 2. Full Space-Time Consistency (`` Repaired) -/

section SpaceTimeConsistency

private lemma space_time_euler_combine {u_t G1_val L_disc L_cont f_val u_next dt dx C_sp M_t : ℝ}
    (hdt : 0 < dt) (hdx : 0 ≤ dx)
    (h_time : |u_next - (u_t + dt * G1_val)| ≤ (1 / 2 : ℝ) * M_t * dt ^ 2)
    (h_pde : G1_val = L_cont + f_val)
    (h_space : |L_disc - L_cont| ≤ C_sp * dx) :
    |u_t + dt * (L_disc + f_val) - u_next| ≤ max C_sp ((1 / 2 : ℝ) * M_t) * dt * (dx + dt) := by
  have hrearr : u_t + dt * (L_disc + f_val) - u_next =
      -(u_next - (u_t + dt * G1_val)) + dt * (L_disc - L_cont) := by rw [h_pde]; ring
  rw [hrearr]
  let C := max C_sp ((1 / 2 : ℝ) * M_t)
  have h1 : |-(u_next - (u_t + dt * G1_val))| ≤ C * dt ^ 2 := by
    rw [abs_neg]
    exact h_time.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg dt))
  have h2 : |dt * (L_disc - L_cont)| ≤ C * dt * dx := by
    rw [abs_mul, abs_of_nonneg hdt.le]
    calc
      dt * |L_disc - L_cont| ≤ dt * (C_sp * dx) := mul_le_mul_of_nonneg_left h_space hdt.le
      _ ≤ dt * (C * dx) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hdx) hdt.le
      _ = C * dt * dx := by ring
  calc
    |-(u_next - (u_t + dt * G1_val)) + dt * (L_disc - L_cont)| ≤
        |-(u_next - (u_t + dt * G1_val))| + |dt * (L_disc - L_cont)| := abs_add_le _ _
    _ ≤ C * dt ^ 2 + C * dt * dx := add_le_add h1 h2
    _ = C * dt * (dx + dt) := by ring

private lemma spatial_consistency_combined {δ T : ℝ} (hδ : 0 < δ) {γ : ℝ → ℝ} (hγ : IsQNLProfile γ)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T))
    {F1 F2 F3 : ℝ × ℝ → ℝ} (hF1 : ContDiffOn ℝ 2 F1 (Icc (-1 - δ) 1 ×ˢ Icc 0 T))
    (hF2 : ContDiffOn ℝ 1 F2 (Icc (-1 - δ) 1 ×ˢ Icc 0 T))
    {M₂ M₃ : ℝ} (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hbdF2 : ∀ p ∈ Icc (-1 - δ) 1 ×ˢ Icc 0 T, |F2 p| ≤ M₂)
    (hbdF3 : ∀ p ∈ Icc (-1 - δ) 1 ×ˢ Icc 0 T, |F3 p| ≤ M₃)
    (hdx0 : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (-1 - δ) 1,
      HasDerivWithinAt (fun z ↦ u z t) (F1 (y, t)) (Icc (-1 - δ) 1) y)
    (hdx1 : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (-1 - δ) 1,
      HasDerivWithinAt (fun z ↦ F1 (z, t)) (F2 (y, t)) (Icc (-1 - δ) 1) y)
    (hdx2 : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (-1 - δ) 1,
      HasDerivWithinAt (fun z ↦ F2 (z, t)) (F3 (y, t)) (Icc (-1 - δ) 1) y)
    (useLeftInterface useSec4 : Bool)
    {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (hrN : r ≤ N) (h2r : useSec4 = true → 2 * r ≤ N + 1)
    (hhor : horizon N r = δ) {i : ℤ} (hi : i ∈ interiorIdx N)
    (hne : useLeftInterface = false → i ≠ N) {t : ℝ} (ht_icc : t ∈ Icc 0 T) :
    let γ_δ := rescaledKernel (horizon N r) γ
    let L_cont := (if useLeftInterface then qnlOpNonlocalInterface else qnlOp)
      (horizon N r) γ_δ (fun y ↦ u y t) (gridPt N i)
    let L_disc := (if useSec4 then discreteQNLOpSec4 else discreteQNLOp)
      N r γ_δ (fun k ↦ u (gridPt N k) t) i
    |L_disc - L_cont| ≤
      (M₂ * (∫ s in (0 : ℝ)..δ, s * rescaledKernel δ γ s) + (1 / 2 : ℝ) * M₃) * Δx N := by
  subst hhor
  let x := gridPt N i
  let dx := Δx N
  have hdx_pos : 0 < dx := Δx_pos hN
  let I1_δ := ∫ s in (0 : ℝ)..horizon N r, s * rescaledKernel (horizon N r) γ s
  have hI1_δ_nn : 0 ≤ I1_δ := intervalIntegral.integral_nonneg hδ.le fun s hs ↦
    mul_nonneg hs.1 (rescaledKernel_nonneg hγ hδ.le s)
  let C_sp := M₂ * I1_δ + (1 / 2 : ℝ) * M₃
  have hcg : ContinuousOn (fun y ↦ u y t) (Icc (-1 - horizon N r) 1) :=
    hu.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun y hy ↦ mk_mem_prod hy ht_icc
  have hcg1 : ContinuousOn (fun y ↦ F1 (y, t)) (Icc (-1 - horizon N r) 1) :=
    hF1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun y hy ↦ mk_mem_prod hy ht_icc
  have hcg2 : ContinuousOn (fun y ↦ F2 (y, t)) (Icc (-1 - horizon N r) 1) :=
    hF2.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun y hy ↦ mk_mem_prod hy ht_icc
  have hd1 := hdx0 t ht_icc
  have hd2 := hdx1 t ht_icc
  have hd3 := hdx2 t ht_icc
  have hbd2 : ∀ y ∈ Icc (-1 - horizon N r) 1, |F2 (y, t)| ≤ M₂ :=
    fun y hy ↦ hbdF2 (y, t) ⟨hy, ht_icc⟩
  have hbd3 : ∀ y ∈ Icc (-1 - horizon N r) 1, |F3 (y, t)| ≤ M₃ :=
    fun y hy ↦ hbdF3 (y, t) ⟨hy, ht_icc⟩
  dsimp only
  by_cases hiN : i ≤ N
  · have hL_disc : (if useSec4 then discreteQNLOpSec4 else discreteQNLOp)
        N r (rescaledKernel (horizon N r) γ) (fun k ↦ u (gridPt N k) t) i =
        discreteQNLOp N r (rescaledKernel (horizon N r) γ) (fun k ↦ u (gridPt N k) t) i := by
      cases useSec4 <;> simp [discreteQNLOpSec4_of_le, discreteQNLOp_of_le, hiN]
    have hL_cont : (if useLeftInterface then qnlOpNonlocalInterface else qnlOp)
        (horizon N r) (rescaledKernel (horizon N r) γ) (fun y ↦ u y t) x =
        nonlocalOp (horizon N r) (rescaledKernel (horizon N r) γ) (fun y ↦ u y t) x := by
      cases useLeftInterface
      · have hlt : i < N := lt_of_le_of_ne hiN (hne rfl)
        have hx_lt : x < 0 := by
          dsimp only [x]; rw [gridPt_apply]
          exact mul_neg_of_neg_of_pos (by exact_mod_cast sub_neg.mpr hlt) hdx_pos
        simp [qnlOp_of_lt_zero _ _ _ hx_lt]
      · have hx_le : x ≤ 0 := by
          dsimp only [x]; rw [gridPt_apply]
          exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast sub_nonpos.mpr hiN) hdx_pos.le
        simp [qnlOpNonlocalInterface_of_le_zero _ _ _ hx_le]
    rw [hL_disc, hL_cont]
    have hnl := nonlocalOp_spatial_consistency hN hr hrN hγ hM₃ hcg hcg1 hcg2
      hd1 hd2 hd3 hbd2 hbd3 hi hiN
    refine hnl.trans (mul_le_mul_of_nonneg_right ?_ hdx_pos.le)
    have hI1_mul : 0 ≤ M₂ * ∫ s in (0 : ℝ)..horizon N r, s * rescaledKernel (horizon N r) γ s :=
      mul_nonneg hM₂ hI1_δ_nn
    linarith [hI1_mul, hM₃]
  · have hi_gtN : (N : ℤ) < i := not_le.mp hiN
    have hx_pos : 0 < x := by
      dsimp only [x]; rw [gridPt_apply]
      exact mul_pos (by exact_mod_cast sub_pos.mpr hi_gtN) hdx_pos
    by_cases hir : i ≤ (N : ℤ) + r
    · have hx_leδ : x ≤ horizon N r := gridPt_le_horizon_of_le hir
      have hL_cont : (if useLeftInterface then qnlOpNonlocalInterface else qnlOp)
          (horizon N r) (rescaledKernel (horizon N r) γ) (fun y ↦ u y t) x =
          transitionalOp (horizon N r) (rescaledKernel (horizon N r) γ) (fun y ↦ u y t) x := by
        cases useLeftInterface <;> simp [qnlOp_of_nonneg_of_le _ _ _ hx_pos.le hx_leδ,
          qnlOpNonlocalInterface_of_pos_of_le _ _ _ hx_pos hx_leδ]
      rw [hL_cont]
      cases useSec4
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have htr := transitionalOp_spatial_consistency hN hr hrN hγ hM₂ hcg hcg1 hcg2
          hd1 hd2 hd3 hbd2 hbd3 hi hi_gtN hir
        refine htr.trans (mul_le_mul_of_nonneg_right ?_ hdx_pos.le)
        linarith [hM₃]
      · simp only [↓reduceIte]
        dsimp only [x]
        exact transitionalOpSec4_spatial_consistency hN hr (h2r rfl) hγ hM₂ hM₃ hcg hcg1 hcg2
          hd1 hd2 hd3 hbd2 hbd3 hi hi_gtN hir
    · have hi_gtr : (N : ℤ) + r < i := not_le.mp hir
      have hx_gtδ : horizon N r < x := by
        dsimp only [x]; rw [gridPt_apply, horizon_def]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : (r : ℤ) < i - N)) hdx_pos
      have hL_disc : (if useSec4 then discreteQNLOpSec4 else discreteQNLOp)
          N r (rescaledKernel (horizon N r) γ) (fun k ↦ u (gridPt N k) t) i =
          discreteQNLOp N r (rescaledKernel (horizon N r) γ) (fun k ↦ u (gridPt N k) t) i := by
        cases useSec4 <;> simp [discreteQNLOpSec4_of_gt, discreteQNLOp_of_gt, hi_gtr]
      have hL_cont : (if useLeftInterface then qnlOpNonlocalInterface else qnlOp)
          (horizon N r) (rescaledKernel (horizon N r) γ) (fun y ↦ u y t) x =
          iteratedDeriv 2 (fun y ↦ u y t) x := by
        cases useLeftInterface <;> simp [qnlOp_of_gt _ _ _ hx_pos.le hx_gtδ,
          qnlOpNonlocalInterface_of_gt _ _ _ hx_pos hx_gtδ]
      rw [hL_disc, hL_cont]
      have hloc := localOp_spatial_consistency hN hr (γ_δ := rescaledKernel (horizon N r) γ)
        hcg hcg1 hcg2 hd1 hd2 hd3 hbd3 hi hi_gtr
      refine hloc.trans (mul_le_mul_of_nonneg_right ?_ hdx_pos.le)
      have hI1_mul : 0 ≤ M₂ * ∫ s in (0 : ℝ)..horizon N r, s * rescaledKernel (horizon N r) γ s :=
        mul_nonneg hM₂ hI1_δ_nn
      linarith [hI1_mul, hM₃]

private lemma consistency_step_bound {δ T : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 0 < T)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u f : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T))
    (useLeftInterface useSec4 : Bool)
    (hpde : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun τ ↦ u x τ)
        ((if useLeftInterface then qnlOpNonlocalInterface else qnlOp)
          δ (rescaledKernel δ γ) (fun y ↦ u y t) x + f x t) t)
    (hf : ∀ x ∈ Ioo (-1 : ℝ) 1, ContinuousWithinAt (f x) (Icc 0 T) 0) :
    ∃ C > 0, ∀ {N r N_T : ℕ}, 1 ≤ N → 1 ≤ r → r ≤ N → (useSec4 = true → 2 * r ≤ N + 1) →
      1 ≤ N_T → horizon N r = δ → ∀ i ∈ interiorIdx N, (useLeftInterface = false → i ≠ N) →
      ∀ n < N_T,
        |u (gridPt N i) (timePt T N_T n) + Δt T N_T *
            ((if useSec4 then discreteQNLOpSec4 else discreteQNLOp) N r (rescaledKernel δ γ)
              (fun k ↦ u (gridPt N k) (timePt T N_T n)) i +
            f (gridPt N i) (timePt T N_T n)) -
          u (gridPt N i) (timePt T N_T (n + 1))| ≤
          C * Δt T N_T * (Δx N + Δt T N_T) := by
  let a : ℝ := -1 - δ
  let b : ℝ := 1
  have hab : a < b := by dsimp only [a, b]; linarith
  let dom : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 T
  let F : ℝ × ℝ → ℝ := Function.uncurry u
  let F1 : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ F dom p (1, 0)
  let F2 : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ F1 dom p (1, 0)
  let F3 : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ F2 dom p (1, 0)
  let G1 : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ F dom p (0, 1)
  let G2 : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ G1 dom p (0, 1)
  have hF1 : ContDiffOn ℝ 2 F1 dom := contDiffOn_dir_deriv hab hT hu (1, 0)
  have hF2 : ContDiffOn ℝ 1 F2 dom := contDiffOn_dir_deriv hab hT hF1 (1, 0)
  have hF3 : ContDiffOn ℝ 0 F3 dom := contDiffOn_dir_deriv hab hT hF2 (1, 0)
  have hG1 : ContDiffOn ℝ 2 G1 dom := contDiffOn_dir_deriv hab hT hu (0, 1)
  have hG2 : ContDiffOn ℝ 1 G2 dom := contDiffOn_dir_deriv hab hT hG1 (0, 1)
  obtain ⟨M₂, hM₂, hbdF2⟩ := compact_bound_nonneg hF2.continuousOn
  obtain ⟨M₃, hM₃, hbdF3⟩ := compact_bound_nonneg hF3.continuousOn
  obtain ⟨Mt, _, hbdG2⟩ := compact_bound_nonneg hG2.continuousOn
  let C_sp := M₂ * (∫ s in (0 : ℝ)..δ, s * rescaledKernel δ γ s) + (1 / 2 : ℝ) * M₃
  let C := max C_sp ((1 / 2 : ℝ) * Mt) + 1
  have hC_pos : 0 < C := by positivity
  have h_pde_ext := hasDerivWithinAt_time_pde hδ hδ1 hT hγ hu useLeftInterface hpde hf
  refine ⟨C, hC_pos, fun {N r N_T} hN hr hrN h2r hNT hhor i hi hne n hn ↦ ?_⟩
  let x := gridPt N i
  let t := timePt T N_T n
  let dt := Δt T N_T
  let dx := Δx N
  have hdt_pos : 0 < dt := Δt_pos hT hNT
  have hdx_pos : 0 < dx := Δx_pos hN
  have hNT_pos : (0 : ℝ) < N_T := by exact_mod_cast hNT
  have ht_mem : t ∈ Ico 0 T := by
    refine ⟨mul_nonneg (Nat.cast_nonneg n) hdt_pos.le, ?_⟩
    dsimp only [t]; rw [timePt_apply, Δt_def]
    have hn_lt : (n : ℝ) < N_T := by exact_mod_cast hn
    calc
      (n : ℝ) * (T / N_T) = ((n : ℝ) / N_T) * T := by ring
      _ < 1 * T := mul_lt_mul_of_pos_right ((div_lt_one hNT_pos).mpr hn_lt) hT
      _ = T := one_mul T
  have htdt_mem : t + dt ∈ Icc 0 T := by
    refine ⟨add_nonneg ht_mem.1 hdt_pos.le, ?_⟩
    dsimp only [t, dt]; rw [timePt_apply, Δt_def]
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ N_T := by exact_mod_cast hn
    calc
      (n : ℝ) * (T / N_T) + T / N_T = (((n + 1 : ℕ) : ℝ) / N_T) * T := by push_cast; ring
      _ ≤ 1 * T := mul_le_mul_of_nonneg_right ((div_le_one hNT_pos).mpr hn1_le) hT.le
      _ = T := one_mul T
  have htp_eq : timePt T N_T (n + 1) = t + dt := by
    simp only [t, dt, timePt_apply]; push_cast; ring
  have hx_dom : x ∈ Icc a b := by
    simpa [x, a, b, hhor] using gridPt_mem_Icc_of_totalIdx hN (interiorIdx_subset_totalIdx N r hi)
  have hx_ioo_11 : x ∈ Ioo (-1 : ℝ) 1 := by
    simp only [mem_interiorIdx] at hi
    have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have h1 : -(N : ℝ) < (i - N : ℤ) := by exact_mod_cast (by omega : -(N : ℤ) < i - N)
    have h2 : ((i - N : ℤ) : ℝ) < N := by exact_mod_cast (by omega : i - N < N)
    have hlo : -(N : ℝ) * dx = -1 := by dsimp only [dx]; rw [Δx_def]; field_simp [hN0]
    have hhi : (N : ℝ) * dx = 1 := by dsimp only [dx]; rw [Δx_def]; field_simp [hN0]
    dsimp only [x, dx] at hlo hhi ⊢
    rw [gridPt_apply]
    exact ⟨by linarith [mul_lt_mul_of_pos_right h1 hdx_pos],
      by linarith [mul_lt_mul_of_pos_right h2 hdx_pos]⟩
  have h_time : |u x (t + dt) - (u x t + dt * G1 (x, t))| ≤ (1 / 2 : ℝ) * Mt * dt ^ 2 := by
    refine abs_euler_time_step_le hdt_pos.le
      (hu.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ ↦ mk_mem_prod hx_dom hτ)
      (hG1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ ↦ mk_mem_prod hx_dom hτ)
      (fun τ hτ ↦ dir_derivWithin_t (hu.of_le (by norm_num)) hx_dom hτ)
      (fun τ hτ ↦ dir_derivWithin_t (hG1.of_le (by norm_num)) hx_dom hτ)
      (fun τ hτ ↦ hbdG2 (x, τ) ⟨hx_dom, hτ⟩) (Ico_subset_Icc_self ht_mem) htdt_mem
  have h_pde := h_pde_ext x hx_ioo_11 t ht_mem
  have h_space := spatial_consistency_combined hδ hγ hu hF1 hF2 hM₂ hM₃ hbdF2 hbdF3
    (fun t' ht' y hy ↦ dir_derivWithin_x (hu.of_le (by norm_num)) ht' hy)
    (fun t' ht' y hy ↦ dir_derivWithin_x (hF1.of_le (by norm_num)) ht' hy)
    (fun t' ht' y hy ↦ dir_derivWithin_x hF2 ht' hy)
    useLeftInterface useSec4 hN hr hrN h2r hhor hi hne (Ico_subset_Icc_self ht_mem)
  rw [hhor] at h_space
  have hcomb := space_time_euler_combine hdt_pos hdx_pos.le h_time h_pde h_space
  rw [htp_eq]
  refine hcomb.trans ?_
  have hC_ge : max C_sp ((1 / 2 : ℝ) * Mt) ≤ C := by dsimp only [C]; linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hdt_pos.le)
    (add_nonneg hdx_pos.le hdt_pos.le)

/-- Uniform `C_δ * Δt * (Δx + Δt)` single-step consistency bound for `discreteQNLOp`:
for any `C^3([-1 - δ, 1] × [0, T])` solution of the QNL PDE with interface-aligned operator
`qnlOpNonlocalInterface` and continuous-at-`0` forcing `f`, there exists a constant `C_δ > 0`
independent of `Δx` and `Δt` satisfying the bound at every interior node `i ∈ interiorIdx N`
and time step `n < N_T`. -/
theorem qnl_consistency {δ T : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 0 < T)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u f : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T))
    (hpde : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun τ ↦ u x τ)
        (qnlOpNonlocalInterface δ (rescaledKernel δ γ) (fun y ↦ u y t) x + f x t) t)
    (hf : ∀ x ∈ Ioo (-1 : ℝ) 1, ContinuousWithinAt (f x) (Icc 0 T) 0) :
    ∃ C > 0, ∀ {N r N_T : ℕ}, 1 ≤ N → 1 ≤ r → r ≤ N → 1 ≤ N_T → horizon N r = δ →
      ∀ i ∈ interiorIdx N, ∀ n < N_T,
        |u (gridPt N i) (timePt T N_T n) + Δt T N_T *
            (discreteQNLOp N r (rescaledKernel δ γ)
              (fun k ↦ u (gridPt N k) (timePt T N_T n)) i +
            f (gridPt N i) (timePt T N_T n)) -
          u (gridPt N i) (timePt T N_T (n + 1))| ≤
          C * Δt T N_T * (Δx N + Δt T N_T) := by
  obtain ⟨C, hC, hbd⟩ := consistency_step_bound hδ hδ1 hT hγ hu true false
    (by simpa using hpde) hf
  refine ⟨C, hC, fun {N r N_T} hN hr hrN hNT hhor i hi n hn ↦ ?_⟩
  simpa using hbd hN hr hrN (fun h ↦ by cases h) hNT hhor i hi (fun h ↦ by cases h) n hn

/-- Uniform `C_δ * Δt * (Δx + Δt)` single-step consistency bound over all `i ∈ interiorIdx N` and
`n < N_T` for the second-moment transitional operator `discreteQNLOpSec4` under `2 * r ≤ N + 1`. -/
theorem qnlSec4_consistency {δ T : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 0 < T)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u f : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T))
    (hpde : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun τ ↦ u x τ)
        (qnlOpNonlocalInterface δ (rescaledKernel δ γ) (fun y ↦ u y t) x + f x t) t)
    (hf : ∀ x ∈ Ioo (-1 : ℝ) 1, ContinuousWithinAt (f x) (Icc 0 T) 0) :
    ∃ C > 0, ∀ {N r N_T : ℕ}, 1 ≤ N → 1 ≤ r → 2 * r ≤ N + 1 → 1 ≤ N_T → horizon N r = δ →
      ∀ i ∈ interiorIdx N, ∀ n < N_T,
        |u (gridPt N i) (timePt T N_T n) + Δt T N_T *
            (discreteQNLOpSec4 N r (rescaledKernel δ γ)
              (fun k ↦ u (gridPt N k) (timePt T N_T n)) i +
            f (gridPt N i) (timePt T N_T n)) -
          u (gridPt N i) (timePt T N_T (n + 1))| ≤
          C * Δt T N_T * (Δx N + Δt T N_T) := by
  obtain ⟨C, hC, hbd⟩ := consistency_step_bound hδ hδ1 hT hγ hu true true
    (by simpa using hpde) hf
  refine ⟨C, hC, fun {N r N_T} hN hr h2r hNT hhor i hi n hn ↦ ?_⟩
  simpa using hbd hN hr (by omega) (fun _ ↦ h2r) hNT hhor i hi (fun h ↦ by cases h) n hn

/-- Off-interface (`i ≠ N`) single-step consistency for unmodified `IsQNLSolution`:
for any `IsQNLSolution` with `u ∈ C^3([-1 - δ, 1] × [0, T])` and continuous-at-`0` forcing `f`,
`discreteQNLOp` satisfies the uniform `C_δ * Δt * (Δx + Δt)` single-step consistency bound at
every interior node `i ≠ N`. -/
theorem qnl_consistency_of_isQNLSolution_ne {δ T : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 0 < T)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u f : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hu_sol : IsQNLSolution δ T (rescaledKernel δ γ) u f u₀)
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T))
    (hf : ∀ x ∈ Ioo (-1 : ℝ) 1, ContinuousWithinAt (f x) (Icc 0 T) 0) :
    ∃ C > 0, ∀ {N r N_T : ℕ}, 1 ≤ N → 1 ≤ r → r ≤ N → 1 ≤ N_T → horizon N r = δ →
      ∀ i ∈ interiorIdx N, i ≠ N → ∀ n < N_T,
        |u (gridPt N i) (timePt T N_T n) + Δt T N_T *
            (discreteQNLOp N r (rescaledKernel δ γ)
              (fun k ↦ u (gridPt N k) (timePt T N_T n)) i +
            f (gridPt N i) (timePt T N_T n)) -
          u (gridPt N i) (timePt T N_T (n + 1))| ≤
          C * Δt T N_T * (Δx N + Δt T N_T) := by
  obtain ⟨C, hC, hbd⟩ := consistency_step_bound hδ hδ1 hT hγ hu false false
    (by simpa using hu_sol.pde) hf
  refine ⟨C, hC, fun {N r N_T} hN hr hrN hNT hhor i hi hne n hn ↦ ?_⟩
  simpa using hbd hN hr hrN (fun h ↦ by cases h) hNT hhor i hi (fun _ ↦ hne) n hn

/-- **Consistency Off the Interface (`i ≠ N`) of `discreteQNLOpSec4` for `IsQNLSolution`**. -/
theorem qnlSec4_consistency_of_isQNLSolution_ne {δ T : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 0 < T)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u f : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hu_sol : IsQNLSolution δ T (rescaledKernel δ γ) u f u₀)
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T))
    (hf : ∀ x ∈ Ioo (-1 : ℝ) 1, ContinuousWithinAt (f x) (Icc 0 T) 0) :
    ∃ C > 0, ∀ {N r N_T : ℕ}, 1 ≤ N → 1 ≤ r → 2 * r ≤ N + 1 → 1 ≤ N_T → horizon N r = δ →
      ∀ i ∈ interiorIdx N, i ≠ N → ∀ n < N_T,
        |u (gridPt N i) (timePt T N_T n) + Δt T N_T *
            (discreteQNLOpSec4 N r (rescaledKernel δ γ)
              (fun k ↦ u (gridPt N k) (timePt T N_T n)) i +
            f (gridPt N i) (timePt T N_T n)) -
          u (gridPt N i) (timePt T N_T (n + 1))| ≤
          C * Δt T N_T * (Δx N + Δt T N_T) := by
  obtain ⟨C, hC, hbd⟩ := consistency_step_bound hδ hδ1 hT hγ hu false true
    (by simpa using hu_sol.pde) hf
  refine ⟨C, hC, fun {N r N_T} hN hr h2r hNT hhor i hi hne n hn ↦ ?_⟩
  simpa using hbd hN hr (by omega) (fun _ ↦ h2r) hNT hhor i hi (fun _ ↦ hne) n hn

end SpaceTimeConsistency

end Papers.arxiv_2105_00601

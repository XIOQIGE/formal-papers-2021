module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongyong Cai, Jingrun Chen, Cheng Wang,
   Changjian Xie, "Convergence Analysis of A Second-order Accurate, Linear Numerical Scheme for
   The Landau-Lifshitz Equation with Large Damping Parameters", arXiv:2111.07537,
   https://arxiv.org/abs/2111.07537. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07537.NeumannConsistency

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Landau–Lifshitz BDF2 Scheme: Consistency and Error Equation

Temporal Taylor consistency bounds, fifth-order symmetric ghost extrapolation, truncation operator
definition, and the discrete error evolution equation for the BDF2 linear projection scheme of
Cai–Chen–Wang–Xie (`arXiv:2111.07537`):

1. **Temporal Taylor consistency bounds**: `bdf2_time_diff_error_le`, `extrap_time_error_le`,
   `gridLinfNorm_extrap_interpVec_sub_le`, and `gridLinfNorm_interpVec_sub_step_le`.
2. **Fifth-order symmetric ghost extrapolation**: `fifth_order_ghost_extrap_le` and
   `fifth_order_ghost_extrap_isLLSolution` (`(exact-5)`).
3. **Truncation error definition and discrete error equation `(ccc73)`**: `truncError` and
   `error_evolution_eq`.

## Source correspondence

* `manuscript_arXiv.tex` (`\label{sec: convergence}`):
  * `\label{exact-4}`, `\label{exact-5}`: `fifth_order_ghost_extrap_le`,
    `fifth_order_ghost_extrap_isLLSolution`
  * `\label{consistency-2}`: `truncError` (estimated in `TruncationError.lean`)
  * `\label{ccc73}`: `error_evolution_eq`
  * `\label{bound-5-1}`: `extrap_time_error_le`, `gridLinfNorm_extrap_interpVec_sub_le`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2111_07537

/-! ### 1. Temporal Taylor Consistency Bounds -/

section TemporalTaylor

private lemma vecNorm_le_sqrt_three_of_comp {v : Fin 3 → ℝ} {B : ℝ}
    (hv : ∀ a : Fin 3, |v a| ≤ B) (hB : 0 ≤ B) :
    vecNorm v ≤ Real.sqrt 3 * B := by
  rw [vecNorm_apply, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 3) hB)]
  refine Real.sqrt_le_sqrt ?_
  rw [vecSqNorm_eq_sum, mul_pow, Real.sq_sqrt (by norm_num)]
  have hsq : ∀ a : Fin 3, v a ^ 2 ≤ B ^ 2 := fun a ↦ by
    rw [← sq_abs (v a)]; exact sq_le_sq' (by linarith [abs_nonneg (v a), hv a]) (hv a)
  linarith [hsq 0, hsq 1, hsq 2]

/-- **BDF2 second-order temporal difference bound**: for `f ∈ C^3([0, T])` with
`|f'''| ≤ M₃` on `(0, T)` and `[t, t + 2k] ⊆ [0, T]`, `k > 0`,
`|(3/2 f(t+2k) - 2 f(t+k) + 1/2 f(t))/k - f'(t+2k)| ≤ (5/6) M₃ k^2`. -/
theorem bdf2_time_diff_error_le {T t k M₃ : ℝ} (hk : 0 < k) (ht0 : 0 ≤ t)
    (htT : t + 2 * k ≤ T) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Set.Icc 0 T))
    (hM3 : ∀ s ∈ Set.Ioo (0 : ℝ) T, |iteratedDerivWithin 3 f (Set.Icc 0 T) s| ≤ M₃) :
    |((3 / 2 : ℝ) * f (t + 2 * k) - 2 * f (t + k) + (1 / 2 : ℝ) * f t) / k -
        derivWithin f (Set.Icc 0 T) (t + 2 * k)| ≤
      (5 / 6 : ℝ) * M₃ * k ^ 2 := by
  have hT_pos : 0 < T := by linarith
  have hI0T_ud := uniqueDiffOn_Icc hT_pos
  have hc_oo : t + k ∈ Set.Ioo (0 : ℝ) T := ⟨by linarith, by linarith⟩
  have hfc : ContDiffAt ℝ 3 f (t + k) := hf.contDiffAt (Icc_mem_nhds hc_oo.1 hc_oo.2)
  have hsubR : Set.uIcc (t + k) (t + 2 * k) ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) htT
  have hsubL : Set.uIcc (t + k) t ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_ge (by linarith)]; exact Set.Icc_subset_Icc ht0 (by linarith)
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2)
    (by linarith : t + k ≠ t + 2 * k) (hf.mono hsubR)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2)
    (by linarith : t + k ≠ t) (hf.mono hsubL)
  let g : ℝ → ℝ := derivWithin f (Set.Icc 0 T)
  have hg_cd : ContDiffOn ℝ 2 g (Set.Icc 0 T) := by
    have h3 := hf
    rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiffOn_succ_iff_derivWithin hI0T_ud] at h3
    exact h3.2.2
  have hgc : ContDiffAt ℝ 2 g (t + k) := hg_cd.contDiffAt (Icc_mem_nhds hc_oo.1 hc_oo.2)
  obtain ⟨ξ₃, hξ₃_mem, hξ₃⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
    (by linarith : t + k ≠ t + 2 * k) (hg_cd.mono hsubR)
  have htay2 : ∀ {y : ℝ}, t + k ≠ y →
      taylorWithinEval f 2 (Set.uIcc (t + k) y) (t + k) y =
        f (t + k) + iteratedDeriv 1 f (t + k) * (y - (t + k)) +
          (1 / 2 : ℝ) * iteratedDeriv 2 f (t + k) * (y - (t + k)) ^ 2 :=
    fun {y} hcy ↦ by
      have hid : ∀ m ≤ 2,
          iteratedDerivWithin m f (Set.uIcc (t + k) y) (t + k) = iteratedDeriv m f (t + k) :=
        fun m hm ↦ by
          rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
            iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hcy)
              (hfc.of_le (by exact_mod_cast Nat.le_succ_of_le hm)) Set.left_mem_uIcc]
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp only [smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, inv_one, mul_one,
        hid 0 (by omega), hid 1 (by omega), hid 2 (by omega), iteratedDeriv_zero]; ring
  have hid_g : ∀ m ≤ 1, iteratedDeriv m g (t + k) = iteratedDeriv (m + 1) f (t + k) :=
    fun m hm ↦ by
      rw [← iteratedDerivWithin_eq_iteratedDeriv hI0T_ud
          (hgc.of_le (by exact_mod_cast (by omega : m ≤ 2))) (Set.Ioo_subset_Icc_self hc_oo),
        ← iteratedDerivWithin_eq_iteratedDeriv hI0T_ud
          (hfc.of_le (by exact_mod_cast (by omega : m + 1 ≤ 3))) (Set.Ioo_subset_Icc_self hc_oo)]
      cases m with
      | zero =>
        rw [iteratedDerivWithin_zero, zero_add, iteratedDerivWithin_one]
      | succ m =>
        have hm0 : m = 0 := by omega
        subst hm0
        simp only [iteratedDerivWithin_succ, iteratedDerivWithin_zero, g]
  have htay1 : taylorWithinEval g 1 (Set.uIcc (t + k) (t + 2 * k)) (t + k) (t + 2 * k) =
      iteratedDeriv 1 f (t + k) + iteratedDeriv 2 f (t + k) * k := by
    have hcy : t + k ≠ t + 2 * k := by linarith
    have hid : ∀ m ≤ 1,
        iteratedDerivWithin m g (Set.uIcc (t + k) (t + 2 * k)) (t + k) =
          iteratedDeriv m g (t + k) :=
      fun m hm ↦ by
        rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hcy)
            (hgc.of_le (by exact_mod_cast Nat.le_succ_of_le hm)) Set.left_mem_uIcc]
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    simp only [smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one,
      inv_one, mul_one, hid 0 (by omega), hid 1 (by omega), hid_g 0 (by omega),
      hid_g 1 (by omega), zero_add, Nat.reduceAdd,
      show t + 2 * k - (t + k) = k by ring]; ring
  have hf3_le : ∀ {ξ : ℝ}, ξ ∈ Set.Ioo (0 : ℝ) T → |iteratedDeriv 3 f ξ| ≤ M₃ := fun {ξ} hξ ↦ by
    rw [← iteratedDerivWithin_eq_iteratedDeriv hI0T_ud
      (hf.contDiffAt (Icc_mem_nhds hξ.1 hξ.2)) (Set.Ioo_subset_Icc_self hξ)]
    exact hM3 ξ hξ
  have hb1 : |iteratedDeriv 3 f ξ₁| ≤ M₃ := hf3_le (by
    rw [Set.uIoo_of_le (by linarith)] at hξ₁_mem
    exact ⟨by linarith [hξ₁_mem.1], by linarith [hξ₁_mem.2]⟩)
  have hb2 : |iteratedDeriv 3 f ξ₂| ≤ M₃ := hf3_le (by
    rw [Set.uIoo_of_ge (by linarith)] at hξ₂_mem
    exact ⟨by linarith [hξ₂_mem.1], by linarith [hξ₂_mem.2]⟩)
  have hb3 : |iteratedDeriv 2 g ξ₃| ≤ M₃ := by
    rw [Set.uIoo_of_le (by linarith)] at hξ₃_mem
    have hξ₃_oo : ξ₃ ∈ Set.Ioo (0 : ℝ) T := ⟨by linarith [hξ₃_mem.1], by linarith [hξ₃_mem.2]⟩
    rw [← iteratedDerivWithin_eq_iteratedDeriv hI0T_ud
      (hg_cd.contDiffAt (Icc_mem_nhds hξ₃_oo.1 hξ₃_oo.2)) (Set.Ioo_subset_Icc_self hξ₃_oo),
      show iteratedDerivWithin 2 g (Set.Icc 0 T) ξ₃ = iteratedDerivWithin 3 f (Set.Icc 0 T) ξ₃ by
        simp only [iteratedDerivWithin_succ, iteratedDerivWithin_zero, g]]
    exact hM3 ξ₃ hξ₃_oo
  have hcomb :
      ((3 / 2 : ℝ) * f (t + 2 * k) - 2 * f (t + k) + (1 / 2 : ℝ) * f t) - k * g (t + 2 * k) =
        ((1 / 4 : ℝ) * iteratedDeriv 3 f ξ₁ - (1 / 12 : ℝ) * iteratedDeriv 3 f ξ₂ -
          (1 / 2 : ℝ) * iteratedDeriv 2 g ξ₃) * k ^ 3 := by
    have hid_alg :
        (3 / 2 : ℝ) * f (t + 2 * k) - 2 * f (t + k) + (1 / 2 : ℝ) * f t - k * g (t + 2 * k) =
          (3 / 2 : ℝ) * (f (t + 2 * k) -
            taylorWithinEval f 2 (Set.uIcc (t + k) (t + 2 * k)) (t + k) (t + 2 * k)) +
          (1 / 2 : ℝ) * (f t - taylorWithinEval f 2 (Set.uIcc (t + k) t) (t + k) t) -
          k * (g (t + 2 * k) -
            taylorWithinEval g 1 (Set.uIcc (t + k) (t + 2 * k)) (t + k) (t + 2 * k)) := by
      rw [htay2 (by linarith), htay2 (by linarith), htay1]
      rw [show t + 2 * k - (t + k) = k by ring, show t - (t + k) = -k by ring]; ring
    rw [hξ₁, hξ₂, hξ₃] at hid_alg
    simp only [show t + 2 * k - (t + k) = k by ring, show t - (t + k) = -k by ring,
      Nat.factorial] at hid_alg
    rw [hid_alg]; ring
  have herr_eq :
      ((3 / 2 : ℝ) * f (t + 2 * k) - 2 * f (t + k) + (1 / 2 : ℝ) * f t) / k - g (t + 2 * k) =
        ((1 / 4 : ℝ) * iteratedDeriv 3 f ξ₁ - (1 / 12 : ℝ) * iteratedDeriv 3 f ξ₂ -
          (1 / 2 : ℝ) * iteratedDeriv 2 g ξ₃) * k ^ 2 := by
    have hdiv := congrArg (· / k) hcomb
    rw [sub_div, mul_div_cancel_left₀ _ hk.ne'] at hdiv
    rw [hdiv]; field_simp [hk.ne']
  change |((3 / 2 : ℝ) * f (t + 2 * k) - 2 * f (t + k) + (1 / 2 : ℝ) * f t) / k - g (t + 2 * k)| ≤ _
  rw [herr_eq, abs_mul, abs_of_nonneg (sq_nonneg k)]
  have htri : |(1 / 4 : ℝ) * iteratedDeriv 3 f ξ₁ - (1 / 12 : ℝ) * iteratedDeriv 3 f ξ₂ -
      (1 / 2 : ℝ) * iteratedDeriv 2 g ξ₃| ≤
      (1 / 4 : ℝ) * M₃ + (1 / 12 : ℝ) * M₃ + (1 / 2 : ℝ) * M₃ := by
    calc |(1 / 4 : ℝ) * iteratedDeriv 3 f ξ₁ - (1 / 12 : ℝ) * iteratedDeriv 3 f ξ₂ -
          (1 / 2 : ℝ) * iteratedDeriv 2 g ξ₃|
        ≤ |(1 / 4 : ℝ) * iteratedDeriv 3 f ξ₁ - (1 / 12 : ℝ) * iteratedDeriv 3 f ξ₂| +
          |(1 / 2 : ℝ) * iteratedDeriv 2 g ξ₃| := abs_sub _ _
      _ ≤ (|(1 / 4 : ℝ) * iteratedDeriv 3 f ξ₁| + |(1 / 12 : ℝ) * iteratedDeriv 3 f ξ₂|) +
          |(1 / 2 : ℝ) * iteratedDeriv 2 g ξ₃| := add_le_add (abs_sub _ _) le_rfl
      _ = (1 / 4 : ℝ) * |iteratedDeriv 3 f ξ₁| + (1 / 12 : ℝ) * |iteratedDeriv 3 f ξ₂| +
          (1 / 2 : ℝ) * |iteratedDeriv 2 g ξ₃| := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12),
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (1 / 4 : ℝ) * M₃ + (1 / 12 : ℝ) * M₃ + (1 / 2 : ℝ) * M₃ := by linarith
  exact (mul_le_mul_of_nonneg_right htri (sq_nonneg k)).trans_eq (by ring)

/-- **Second-order temporal extrapolation error bound** `(bound-5-1)`: for `f ∈ C^2([0, T])`
with `|f''| ≤ M₂` on `(0, T)` and `[t, t + 2k] ⊆ [0, T]`, `k > 0`,
`|(2 f(t+k) - f(t)) - f(t+2k)| ≤ M₂ k^2`. -/
theorem extrap_time_error_le {T t k M₂ : ℝ} (hk : 0 < k) (ht0 : 0 ≤ t) (htT : t + 2 * k ≤ T)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T))
    (hM2 : ∀ s ∈ Set.Ioo (0 : ℝ) T, |iteratedDerivWithin 2 f (Set.Icc 0 T) s| ≤ M₂) :
    |(2 * f (t + k) - f t) - f (t + 2 * k)| ≤ M₂ * k ^ 2 := by
  have hT_pos : 0 < T := by linarith
  have hI0T_ud := uniqueDiffOn_Icc hT_pos
  have hc_oo : t + k ∈ Set.Ioo (0 : ℝ) T := ⟨by linarith, by linarith⟩
  have hfc : ContDiffAt ℝ 2 f (t + k) := hf.contDiffAt (Icc_mem_nhds hc_oo.1 hc_oo.2)
  have hsubR : Set.uIcc (t + k) (t + 2 * k) ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) htT
  have hsubL : Set.uIcc (t + k) t ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_ge (by linarith)]; exact Set.Icc_subset_Icc ht0 (by linarith)
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
    (by linarith : t + k ≠ t + 2 * k) (hf.mono hsubR)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
    (by linarith : t + k ≠ t) (hf.mono hsubL)
  have htay1 : ∀ {y : ℝ}, t + k ≠ y →
      taylorWithinEval f 1 (Set.uIcc (t + k) y) (t + k) y =
        f (t + k) + iteratedDeriv 1 f (t + k) * (y - (t + k)) := fun {y} hcy ↦ by
    have hid : ∀ m ≤ 1,
        iteratedDerivWithin m f (Set.uIcc (t + k) y) (t + k) = iteratedDeriv m f (t + k) :=
      fun m hm ↦ by
        rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hcy)
            (hfc.of_le (by exact_mod_cast Nat.le_succ_of_le hm)) Set.left_mem_uIcc]
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    simp only [smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one,
      inv_one, mul_one, hid 0 (by omega), hid 1 (by omega), iteratedDeriv_zero]; ring
  have hf2_le : ∀ {ξ : ℝ}, ξ ∈ Set.Ioo (0 : ℝ) T → |iteratedDeriv 2 f ξ| ≤ M₂ := fun {ξ} hξ ↦ by
    rw [← iteratedDerivWithin_eq_iteratedDeriv hI0T_ud
      (hf.contDiffAt (Icc_mem_nhds hξ.1 hξ.2)) (Set.Ioo_subset_Icc_self hξ)]
    exact hM2 ξ hξ
  have hb1 : |iteratedDeriv 2 f ξ₁| ≤ M₂ := hf2_le (by
    rw [Set.uIoo_of_le (by linarith)] at hξ₁_mem
    exact ⟨by linarith [hξ₁_mem.1], by linarith [hξ₁_mem.2]⟩)
  have hb2 : |iteratedDeriv 2 f ξ₂| ≤ M₂ := hf2_le (by
    rw [Set.uIoo_of_ge (by linarith)] at hξ₂_mem
    exact ⟨by linarith [hξ₂_mem.1], by linarith [hξ₂_mem.2]⟩)
  have herr_eq : (2 * f (t + k) - f t) - f (t + 2 * k) =
      -((1 / 2 : ℝ) * (iteratedDeriv 2 f ξ₁ + iteratedDeriv 2 f ξ₂) * k ^ 2) := by
    have hid_alg : (2 * f (t + k) - f t) - f (t + 2 * k) =
        -(f (t + 2 * k) - taylorWithinEval f 1 (Set.uIcc (t + k) (t + 2 * k)) (t + k) (t + 2 * k)) -
        (f t - taylorWithinEval f 1 (Set.uIcc (t + k) t) (t + k) t) := by
      rw [htay1 (by linarith), htay1 (by linarith)]; ring
    rw [hξ₁, hξ₂] at hid_alg
    simp only [show t + 2 * k - (t + k) = k by ring, show t - (t + k) = -k by ring,
      Nat.factorial] at hid_alg
    rw [hid_alg]; ring
  rw [herr_eq, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_nonneg (sq_nonneg k)]
  have htri : |iteratedDeriv 2 f ξ₁ + iteratedDeriv 2 f ξ₂| ≤ 2 * M₂ :=
    (abs_add_le _ _).trans (by linarith)
  nlinarith [sq_nonneg k]

/-- Uniform $\ell^\infty$ extrapolation error bound:
`‖extrapVec (𝒫_h m(t)) (𝒫_h m(t+k)) - 𝒫_h m(t+2k)‖_∞ ≤ √3 * M₂ * k^2`. -/
theorem gridLinfNorm_extrap_interpVec_sub_le (N : ℕ) {T t k M₂ : ℝ} (hk : 0 < k)
    (ht0 : 0 ≤ t) (htT : t + 2 * k ≤ T) (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (ht2 : ∀ x ∈ cubeDomain, ∀ a : Fin 3, ContDiffOn ℝ 2 (fun τ ↦ m τ x a) (Set.Icc 0 T))
    (hM2 : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ a : Fin 3,
      |iteratedDerivWithin 2 (fun s ↦ m s x a) (Set.Icc 0 T) τ| ≤ M₂) :
    let h : ℝ := 1 / (N : ℝ)
    gridLinfNorm (extrapVec (interpVec (N := N) h (m t)) (interpVec (N := N) h (m (t + k))) -
      interpVec (N := N) h (m (t + 2 * k))) ≤ Real.sqrt 3 * M₂ * k ^ 2 := by
  intro h
  have hM2_nn : 0 ≤ M₂ := le_trans (abs_nonneg _)
    (hM2 0 ⟨le_rfl, by linarith⟩ 0 ((mem_cubeDomain_iff 0).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩) 0)
  rw [gridLinfNorm_le_iff (by positivity)]
  intro p
  refine (vecNorm_le_sqrt_three_of_comp (fun a ↦ ?_) (mul_nonneg hM2_nn (sq_nonneg k))).trans_eq
    (by ring)
  have hx := cellPoint_mem_cubeDomain (N := N) p
  simpa only [Pi.sub_apply, extrapVec_apply, interpVec_apply, Pi.smul_apply, smul_eq_mul] using
    extrap_time_error_le hk ht0 htT (ht2 _ hx a) fun s hs ↦
      hM2 s (Set.Ioo_subset_Icc_self hs) _ hx a

/-- Uniform $\ell^\infty$ single-step difference bound for the continuous solution:
`‖𝒫_h m(t₁) - 𝒫_h m(t₂)‖_∞ ≤ √3 * M₁ * |t₁ - t₂|`. -/
theorem gridLinfNorm_interpVec_sub_step_le (N : ℕ) {T t₁ t₂ M₁ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) T) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) T)
    (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (ht1 : ∀ x ∈ cubeDomain, ∀ a : Fin 3, ContDiffOn ℝ 1 (fun τ ↦ m τ x a) (Set.Icc 0 T))
    (hM1 : ∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ cubeDomain, ∀ a : Fin 3,
      |derivWithin (fun s ↦ m s x a) (Set.Icc 0 T) τ| ≤ M₁) :
    let h : ℝ := 1 / (N : ℝ)
    gridLinfNorm (interpVec (N := N) h (m t₁) - interpVec (N := N) h (m t₂)) ≤
      Real.sqrt 3 * M₁ * |t₁ - t₂| := by
  intro h
  have hM1_nn : 0 ≤ M₁ := le_trans (abs_nonneg _)
    (hM1 t₁ ht₁ 0 ((mem_cubeDomain_iff 0).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩) 0)
  rw [gridLinfNorm_le_iff (by positivity)]
  intro p
  refine (vecNorm_le_sqrt_three_of_comp (fun a ↦ ?_) (mul_nonneg hM1_nn (abs_nonneg _))).trans_eq
    (by ring)
  have hx := cellPoint_mem_cubeDomain (N := N) p
  have hmv := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (((ht1 _ hx a).differentiableOn (by norm_num)) s hs).hasDerivWithinAt)
    (fun s hs ↦ hM1 s hs _ hx a) ht₂ ht₁
  simpa only [Real.norm_eq_abs, Pi.sub_apply, interpVec_apply, mul_comm M₁ |t₁ - t₂|] using hmv

end TemporalTaylor

/-! ### 2. Fifth-Order Ghost Extrapolation `(exact-5)` -/

section GhostExtrapolation

/-- **One-dimensional fifth-order symmetric ghost extrapolation** `(exact-5)`: if `f` is `C^5` on
`[c - r, c + r]` (`r > 0`) with `f'(c) = 0` and `f'''(c) = 0`, and `|f^{(5)}| ≤ M₅` on
`(c - h/2, c + h/2)`, then `|f(c - h/2) - f(c + h/2)| ≤ (M₅ / 1920) h^5` for `0 < h ≤ 2r`. -/
theorem fifth_order_ghost_extrap_le {c r h M₅ : ℝ} (hr : 0 < r) (hh_pos : 0 < h)
    (hh_le : h ≤ 2 * r) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 5 f (Set.Icc (c - r) (c + r)))
    (hf1 : deriv f c = 0) (hf3 : iteratedDeriv 3 f c = 0)
    (hM5 : ∀ s ∈ Set.Ioo (c - h / 2) (c + h / 2), |iteratedDeriv 5 f s| ≤ M₅) :
    |f (c - h / 2) - f (c + h / 2)| ≤ (M₅ / 1920) * h ^ 5 := by
  have hc_nhds : Set.Icc (c - r) (c + r) ∈ nhds c := Icc_mem_nhds (by linarith) (by linarith)
  have hfc : ContDiffAt ℝ 5 f c := hf.contDiffAt hc_nhds
  have hsubR : Set.uIcc c (c + h / 2) ⊆ Set.Icc (c - r) (c + r) := by
    rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) (by linarith)
  have hsubL : Set.uIcc c (c - h / 2) ⊆ Set.Icc (c - r) (c + r) := by
    rw [Set.uIcc_of_ge (by linarith)]; exact Set.Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 4)
    (by linarith : c ≠ c + h / 2) (hf.mono hsubR)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 4)
    (by linarith : c ≠ c - h / 2) (hf.mono hsubL)
  have htay4 : ∀ {y : ℝ}, c ≠ y →
      taylorWithinEval f 4 (Set.uIcc c y) c y =
        f c + (1 / 2 : ℝ) * iteratedDeriv 2 f c * (y - c) ^ 2 +
          (1 / 24 : ℝ) * iteratedDeriv 4 f c * (y - c) ^ 4 := fun {y} hcy ↦ by
    have hid : ∀ m ≤ 4, iteratedDerivWithin m f (Set.uIcc c y) c = iteratedDeriv m f c :=
      fun m hm ↦ by
        rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hcy)
            (hfc.of_le (by exact_mod_cast Nat.le_succ_of_le hm)) Set.left_mem_uIcc]
    have hf1' : iteratedDeriv 1 f c = 0 := by rw [iteratedDeriv_one]; exact hf1
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      show Nat.factorial 3 = 6 by norm_num, show Nat.factorial 4 = 24 by norm_num,
      Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, inv_one, mul_one,
      hid 0 (by omega), hid 1 (by omega), hid 2 (by omega), hid 3 (by omega), hid 4 (by omega),
      iteratedDeriv_zero, hf1', hf3]; ring
  have hb1 : |iteratedDeriv 5 f ξ₁| ≤ M₅ := by
    rw [Set.uIoo_of_le (by linarith)] at hξ₁_mem
    exact hM5 ξ₁ ⟨by linarith [hξ₁_mem.1], by linarith [hξ₁_mem.2]⟩
  have hb2 : |iteratedDeriv 5 f ξ₂| ≤ M₅ := by
    rw [Set.uIoo_of_ge (by linarith)] at hξ₂_mem
    exact hM5 ξ₂ ⟨by linarith [hξ₂_mem.1], by linarith [hξ₂_mem.2]⟩
  have hdiff : f (c - h / 2) - f (c + h / 2) =
      -((iteratedDeriv 5 f ξ₂ + iteratedDeriv 5 f ξ₁) * h ^ 5 / 3840) := by
    have hid_alg : f (c - h / 2) - f (c + h / 2) =
        (f (c - h / 2) - taylorWithinEval f 4 (Set.uIcc c (c - h / 2)) c (c - h / 2)) -
        (f (c + h / 2) - taylorWithinEval f 4 (Set.uIcc c (c + h / 2)) c (c + h / 2)) := by
      rw [htay4 (by linarith), htay4 (by linarith)]
      rw [show c - h / 2 - c = -(h / 2) by ring, show c + h / 2 - c = h / 2 by ring]; ring
    rw [hξ₁, hξ₂] at hid_alg
    simp only [show c + h / 2 - c = h / 2 by ring, show c - h / 2 - c = -(h / 2) by ring,
      show Nat.factorial 5 = 120 by norm_num, Nat.cast_ofNat] at hid_alg
    rw [hid_alg]; ring
  rw [hdiff, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3840),
    abs_of_nonneg (pow_nonneg hh_pos.le 5)]
  have htri : |iteratedDeriv 5 f ξ₂ + iteratedDeriv 5 f ξ₁| ≤ 2 * M₅ :=
    (abs_add_le _ _).trans (by linarith)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htri (pow_nonneg hh_pos.le 5))
    (by norm_num)).trans_eq (by ring)

/-- **Fifth-order symmetric ghost extrapolation for classical LL solutions `(exact-5)`**:
given `IsLLSolution α T m₀ m` (`α > 0`, `T > 0`) and a smooth extension `mExt` agreeing with `m` on
`cubeDomain` along the normal coordinate `x_j ∈ {0, 1}`, symmetric reflection across `x_j = c`
satisfies `|mExt t (update x j (c - h/2)) a - mExt t (update x j (c + h/2)) a| ≤ (M₅/1920) h^5`. -/
theorem fifth_order_ghost_extrap_isLLSolution {α T r h M₅ : ℝ} (hα : 0 < α) (hT : 0 < T)
    (hr : 0 < r) (hh_pos : 0 < h) (hh_le : h ≤ 2 * r)
    {m₀ : (Fin 3 → ℝ) → Fin 3 → ℝ} {m mExt : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hsol : IsLLSolution α T m₀ m)
    (hx4 : ∀ t ∈ Set.Icc 0 T, ∀ a : Fin 3, ContDiffOn ℝ 4 (fun x ↦ m t x a) cubeDomain)
    (hxt2 : ∀ a : Fin 3,
      ContDiffOn ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) ↦ m q.1 q.2 a) (Set.Icc 0 T ×ˢ cubeDomain))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {x : Fin 3 → ℝ} (hx : x ∈ cubeDomain)
    {j : Fin 3} (hxj : x j = 0 ∨ x j = 1) (a : Fin 3)
    (hagree : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      mExt t (Function.update x j s) a = m t (Function.update x j s) a)
    (hext5 : ContDiffOn ℝ 5 (fun s ↦ mExt t (Function.update x j s) a)
      (Set.Icc (x j - r) (x j + r)))
    (hM5 : ∀ s ∈ Set.Ioo (x j - h / 2) (x j + h / 2),
      |iteratedDeriv 5 (fun σ ↦ mExt t (Function.update x j σ) a) s| ≤ M₅) :
    |mExt t (Function.update x j (x j - h / 2)) a -
      mExt t (Function.update x j (x j + h / 2)) a| ≤ (M₅ / 1920) * h ^ 5 := by
  have hI01_ud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hxj_cc : x j ∈ Set.Icc (0 : ℝ) 1 := (mem_cubeDomain_iff x).mp hx j
  have hfc : ContDiffAt ℝ 5 (fun s ↦ mExt t (Function.update x j s) a) (x j) :=
    hext5.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hm_deriv1 : deriv (fun s ↦ mExt t (Function.update x j s) a) (x j) = 0 := by
    have h1 := congrFun (((isLLSolution_def _ _ _ _).mp hsol).2.2.1 t ht x hx j hxj) a
    simp only [spatialDeriv_apply, Pi.zero_apply] at h1
    have hcongr : derivWithin (fun s ↦ mExt t (Function.update x j s) a) (Set.Icc 0 1) (x j) =
        derivWithin (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j) :=
      derivWithin_congr hagree (hagree (x j) hxj_cc)
    rw [← iteratedDeriv_one,
      ← iteratedDerivWithin_eq_iteratedDeriv hI01_ud (hfc.of_le (by norm_num)) hxj_cc,
      iteratedDerivWithin_one, hcongr, h1]
  have hm_deriv3 : iteratedDeriv 3 (fun s ↦ mExt t (Function.update x j s) a) (x j) = 0 := by
    have h3 := third_normal_deriv_eq_zero_of_isLLSolution hα hT hsol hx4 hxt2 ht hx hxj a
    have hcongr :
        iteratedDerivWithin 3 (fun s ↦ mExt t (Function.update x j s) a) (Set.Icc 0 1) (x j) =
          iteratedDerivWithin 3 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j) :=
      iteratedDerivWithin_congr hagree hxj_cc
    rw [← iteratedDerivWithin_eq_iteratedDeriv hI01_ud (hfc.of_le (by norm_num)) hxj_cc,
      hcongr, h3]
  exact fifth_order_ghost_extrap_le hr hh_pos hh_le hext5 hm_deriv1 hm_deriv3 hM5

end GhostExtrapolation

/-! ### 3. Truncation Operator and Discrete Error Equation `(ccc73)` -/

section ErrorEquation

private lemma cross_bilin_sub (u₁ u₂ L₁ L₂ : Fin 3 → ℝ) :
    u₁ ⨯₃ L₁ - u₂ ⨯₃ L₂ = (u₁ - u₂) ⨯₃ L₁ + u₂ ⨯₃ (L₁ - L₂) := by
  ext a
  fin_cases a <;> simp [crossProduct] <;> ring

/-- Local truncation error `τ^{n+2}` at time step `n` for grid trajectory `um : ℕ → GridVec N`:
`τ^{n+2} = ((3/2) \um^{n+2} - 2 \um^{n+1} + (1/2) \um^n)/k + \hat{\um}^{n+2} × Δ_h \hat{\um}^{n+2}`
`          - α Δ_h \um^{n+2} - α |𝒜_h ∇_h \hat{\um}^{n+2}|^2 \hat{\um}^{n+2}`. -/
noncomputable def truncError (N : ℕ) (h k α : ℝ) (um : ℕ → GridVec N) (n : ℕ) : GridVec N :=
  fun p ↦
    ((3 / (2 * k)) • um (n + 2) p - (2 / k) • um (n + 1) p + (1 / (2 * k)) • um n p) +
      (extrapVec (um n) (um (n + 1)) p ⨯₃ vecLaplacian N h (extrapVec (um n) (um (n + 1))) p) -
      α • vecLaplacian N h (um (n + 2)) p -
      (α * avgGradSq N h (extrapVec (um n) (um (n + 1))) p) •
        extrapVec (um n) (um (n + 1)) p

theorem truncError_def (N : ℕ) (h k α : ℝ) (um : ℕ → GridVec N) (n : ℕ) :
    truncError N h k α um n = fun p ↦
      ((3 / (2 * k)) • um (n + 2) p - (2 / k) • um (n + 1) p + (1 / (2 * k)) • um n p) +
        (extrapVec (um n) (um (n + 1)) p ⨯₃ vecLaplacian N h (extrapVec (um n) (um (n + 1))) p) -
        α • vecLaplacian N h (um (n + 2)) p -
        (α * avgGradSq N h (extrapVec (um n) (um (n + 1))) p) •
          extrapVec (um n) (um (n + 1)) p := by rfl

@[simp, grind =] theorem truncError_apply (N : ℕ) (h k α : ℝ) (um : ℕ → GridVec N) (n : ℕ)
    (p : Fin N × Fin N × Fin N) :
    truncError N h k α um n p =
      ((3 / (2 * k)) • um (n + 2) p - (2 / k) • um (n + 1) p + (1 / (2 * k)) • um n p) +
        (extrapVec (um n) (um (n + 1)) p ⨯₃ vecLaplacian N h (extrapVec (um n) (um (n + 1))) p) -
        α • vecLaplacian N h (um (n + 2)) p -
        (α * avgGradSq N h (extrapVec (um n) (um (n + 1))) p) •
          extrapVec (um n) (um (n + 1)) p := by rfl

/-- **Pointwise discrete error evolution identity `(ccc73)`**: subtracting Algorithm 2.2
`IsAlg22Step` from `truncError` gives the exact error equation for
`e n = um n - m n`, `tilde_e n = um n - tilde_m n`, and `hat_e = extrapVec (e n) (e (n + 1))`. -/
theorem error_evolution_eq (N : ℕ) (h k α : ℝ) (um m tilde_m : ℕ → GridVec N) (n : ℕ)
    (hstep : IsAlg22Step N h k α (m n) (m (n + 1)) (m (n + 2)) (tilde_m (n + 2))) :
    let e : ℕ → GridVec N := fun q ↦ um q - m q
    let tilde_e : ℕ → GridVec N := fun q ↦ um q - tilde_m q
    let hat_e : GridVec N := extrapVec (e n) (e (n + 1))
    let hat_m : GridVec N := extrapVec (m n) (m (n + 1))
    let hat_um : GridVec N := extrapVec (um n) (um (n + 1))
    ∀ p : Fin N × Fin N × Fin N,
      ((3 / (2 * k)) • tilde_e (n + 2) p - (2 / k) • e (n + 1) p + (1 / (2 * k)) • e n p) =
        -(hat_m p ⨯₃ vecLaplacian N h hat_e p) -
          (hat_e p ⨯₃ vecLaplacian N h hat_um p) +
          α • vecLaplacian N h (tilde_e (n + 2)) p +
          (α * avgGradSq N h hat_um p) • hat_e p +
          truncError N h k α um n p +
          (α * avgGradDot N h (hat_um + hat_m) hat_e p) • hat_m p := by
  intro e tilde_e hat_e hat_m hat_um p
  have halg := ((isAlg22Step_def _ _ _ _ _ _ _ _).mp hstep).1 p
  have hhat_sub : hat_um - hat_m = hat_e := by
    ext q a; simp only [hat_um, hat_m, hat_e, e, extrapVec_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  have hhat_eq : hat_um p - hat_m p = hat_e p := congrFun hhat_sub p
  have hlap_sub : vecLaplacian N h hat_um - vecLaplacian N h hat_m = vecLaplacian N h hat_e := by
    rw [← vecLaplacian_sub, hhat_sub]
  have hlap_eq : vecLaplacian N h hat_um p - vecLaplacian N h hat_m p =
      vecLaplacian N h hat_e p := congrFun hlap_sub p
  have hcross :
      hat_um p ⨯₃ vecLaplacian N h hat_um p - hat_m p ⨯₃ vecLaplacian N h hat_m p =
        hat_m p ⨯₃ vecLaplacian N h hat_e p + hat_e p ⨯₃ vecLaplacian N h hat_um p := by
    rw [cross_bilin_sub, hhat_eq, hlap_eq, add_comm]
  have havg_sub : avgGradSq N h hat_um p - avgGradSq N h hat_m p =
      avgGradDot N h (hat_um + hat_m) hat_e p := by
    rw [avgGradSq_sub_eq, hhat_sub]
  have hlap_te : vecLaplacian N h (tilde_e (n + 2)) p =
      vecLaplacian N h (um (n + 2)) p - vecLaplacian N h (tilde_m (n + 2)) p := by
    change vecLaplacian N h (um (n + 2) - tilde_m (n + 2)) p = _
    rw [vecLaplacian_sub]; rfl
  ext a
  rw [← havg_sub, hlap_te]
  have ha_alg := congrFun halg a
  have ha_cr := congrFun hcross a
  have ha_hat : hat_um p a = hat_m p a + hat_e p a := by
    have := congrFun hhat_eq a
    simp only [Pi.sub_apply] at this
    linarith
  have hte2 : tilde_e (n + 2) p a = um (n + 2) p a - tilde_m (n + 2) p a := rfl
  have he1 : e (n + 1) p a = um (n + 1) p a - m (n + 1) p a := rfl
  have he0 : e n p a = um n p a - m n p a := rfl
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    truncError_apply] at ha_alg ha_cr ⊢
  dsimp only [hat_um, hat_m, hat_e] at ha_cr ha_hat ⊢
  rw [hte2, he1, he0, ha_hat]
  ring_nf at ha_alg ha_cr ⊢
  linarith [ha_alg, ha_cr]

end ErrorEquation

end Papers.arxiv_2111_07537

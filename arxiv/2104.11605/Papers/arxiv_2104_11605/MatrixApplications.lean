/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "A new look at the
   Hardy-Littlewood-Pólya inequality of majorization", arXiv:2104.11605 (arXiv:2104.11605v1),
   https://arxiv.org/abs/2104.11605, DOI: https://doi.org/10.1016/j.jmaa.2021.125211. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11605.MajorizationInequalities
public import Papers.arxiv_2104_11605.MatrixEntropy

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Symmetric Matrix Trace Majorization, Petz–Chung Inequality, and Multiplicative Parallelogram Law

This module formalizes the matrix inequalities in Section 5 (`main.tex:1080–1104` and
`main.tex:1154–1172`) of `main.tex` (`arXiv:2104.11605v1`):

1. **Symmetric matrix trace majorization and Petz–Chung inequality (Section 5 Theorem 9,
   `main.tex:1154–1172`)**:
   * **Literal-statement counterexample (`not_trace_majorization_unrepaired_quartic`)**:
     for the `C¹`, nondecreasing, convex function `f(t) = max(t, 0) ^ 4` on `ℝ`, explicit
     `2 × 2` positive definite real symmetric matrices `A₁ ≥ A₂ > 0` and `B₁, B₂ > 0` satisfy
     `A₁ ≤ B₁` and `A₁ + A₂ = B₁ + B₂`, yet `Tr(f(A₁)) + Tr(f(A₂)) > Tr(f(B₁)) + Tr(f(B₂))`
     because `f'` is not `2 × 2` operator monotone.
   * **Repaired Theorem 9 (`traceFun_prefix_sum_le_of_spectralSubset`,
     `traceFun_sum_le_of_spectralSubset`, `traceFun_prefix_sum_le_of_isMatrixMonotoneOn_deriv`,
     `traceFun_sum_le_of_isMatrixMonotoneOn_deriv`, `traceFun_prefix_sum_le_of_monotone`,
     `traceFun_sum_le_of_monotone`)**: adding `IsMatrixMonotoneOn N s (deriv f)` restores
     both prefix and full-sum trace inequalities; moreover, under `MonotoneOn f (Set.Ici 0)` and
     `0 ≤ A k`, the repaired theorem covers `f(t) = t ^ 2` directly without requiring `0 ≤ B k`.
   * **Unconditional Petz–Chung quadratic trace inequality (`petz_chung_trace_sq_prefix_le`,
     `petz_chung_trace_sq_le`)**: for all `N, n : ℕ` and any `A, B : Fin n → Sym(N, ℝ)` with
     `Antitone A`, `0 ≤ A k`, and `∑_{k ≤ j} A k ≤ ∑_{k ≤ j} B k`, Abel summation yields the sharp
     quadratic-remainder inequality `∑_{k ≤ j} (Tr(A_k ^ 2) + ‖A_k - B_k‖_F ^ 2) ≤ ∑_{k ≤ j}
     Tr(B_k ^ 2)` and hence `∑_k Tr(A_k ^ 2) ≤ ∑_k Tr(B_k ^ 2)`.
2. **Multiplicative generalized parallelogram law for commuting positive definite pairs (Section 5
   Remark 7, `main.tex:1080–1104`)**:
   * **Loewner logarithm order and sum identity (`posDef_mul_and_cfc_log_of_commute`,
     `posDef_commute_cfc_log_order_and_add`)**: for positive definite `A₁, A₂, B₁, B₂ ∈ Sym(N, ℝ)`
     with `B₂ ≤ A₂ ≤ A₁ ≤ B₁`, `Commute A₁ A₂`, `Commute B₁ B₂`, and `(A₁ A₂)^{1/2} =
     (B₁ B₂)^{1/2}`, one has `A₁ A₂ = B₁ B₂`, `log B₂ ≤ log A₂ ≤ log A₁ ≤ log B₁`, and
     `log A₁ + log A₂ = log B₁ + log B₂`.
   * **Unconditional trace inequality (`traceFun_add_le_of_posDef_commute_sqrt_eq`)**: although
     `main.tex:1095–1097` appeals to Example 5(b) (`Tr(f(e^X))`, whose differential is not isotone
     between non-commuting pairs `(A₁, A₂)` and `(B₁, B₂)`), the conclusion
     `Tr(f(A₁)) + Tr(f(A₂)) ≤ Tr(f(B₁)) + Tr(f(B₂))` holds unconditionally for **every** function
     `f : ℝ → ℝ` with `t ↦ f(e^t)` convex on `ℝ` (dropping `C¹` and monotonicity of `f`), proved by
     decomposing `ℝ^N` into eigenspaces of `M = A₁ A₂ = B₁ B₂` and applying Courant–Fischer
     Loewner monotonicity on each eigenspace.
   * **Non-commuting `2 × 2` witness
     (`exists_noncommuting_posDef_multiplicative_parallelogram_witness`)**:
     exhibits positive definite `A₁, A₂, B₁, B₂ ∈ Sym(2, ℝ)` satisfying all hypotheses of Remark 7
     with `A₁ B₁ ≠ B₁ A₁`.

## Main declarations

* `not_trace_majorization_unrepaired_quartic`
* `traceFun_prefix_sum_le_of_spectralSubset`, `traceFun_sum_le_of_spectralSubset`
* `traceFun_prefix_sum_le_of_isMatrixMonotoneOn_deriv`,
  `traceFun_sum_le_of_isMatrixMonotoneOn_deriv`
* `traceFun_prefix_sum_le_of_monotone`, `traceFun_sum_le_of_monotone`
* `petz_chung_trace_sq_prefix_le`, `petz_chung_trace_sq_le`
* `posDef_mul_and_cfc_log_of_commute`, `posDef_commute_cfc_log_order_and_add`
* `traceFun_add_le_of_posDef_commute_sqrt_eq`,
  `convexOn_inv_comp_exp_not_monotoneOn`,
  `exists_noncommuting_posDef_multiplicative_parallelogram_witness`

## Source correspondence

Read against `main.tex` (`arXiv:2104.11605v1`):

* Section 5 Remark 7 (`main.tex:1080–1104`): `posDef_mul_and_cfc_log_of_commute` through
  `exists_noncommuting_posDef_multiplicative_parallelogram_witness`.
* Section 5 Theorem 9 & Petz–Chung special case (`main.tex:1154–1172`):
  `not_trace_majorization_unrepaired_quartic` through `petz_chung_trace_sq_le`.

## Formalization notes

* **Section 5 Theorem 9 (`main.tex:1154–1170`)**: convexity, differentiability, and monotonicity of
  `f : ℝ → ℝ` do not suffice for `∑_k Tr(f(A_k)) ≤ ∑_k Tr(f(B_k))` when `N ≥ 2` because Example 5's
  isotone-differential claim requires `f'` to be `N × N` operator monotone
  (`not_trace_majorization_unrepaired_quartic`); repaired by requiring
  `IsMatrixMonotoneOn N _ (deriv f)` (`traceFun_sum_le_of_isMatrixMonotoneOn_deriv`), while the
  Petz–Chung case `f(t) = t ^ 2` (`f'(t) = 2 t`, which is operator monotone) holds unconditionally
  (`petz_chung_trace_sq_le`).
* **Section 5 Remark 7 (`main.tex:1095–1103`)**: the proof sketch cites Example 5(b) for
  `X ↦ Tr(f(e^X))`, whose differential is not isotone when `A₁` and `B₁` do not commute, but the
  stated inequality `Tr(f(A₁)) + Tr(f(A₂)) ≤ Tr(f(B₁)) + Tr(f(B₂))` is true unconditionally (and
  without `C¹` or monotonicity of `f`) via eigenspace decomposition of `A₁ A₂ = B₁ B₂`
  (`traceFun_add_le_of_posDef_commute_sqrt_eq`).
-/

public section

namespace Papers.arxiv_2104_11605

open Filter Finset Function
open scoped Topology ContDiff Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Section 5 Theorem 9: trace majorization counterexample, repair, and Petz–Chung -/

section MatrixTraceMajorization

private lemma hasDerivAt_max_zero_pow_four (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ max s 0 ^ 4) (4 * max t 0 ^ 3) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ max s 0 ^ 4) =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      simp [max_eq_right (le_of_lt hs)]
    have h0 : 4 * max t 0 ^ 3 = 0 := by simp [max_eq_right (le_of_lt ht)]
    rw [h0]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have h04 : (0 : ℝ) ^ 4 = 0 := by norm_num
    have h03 : 4 * max (0 : ℝ) 0 ^ 3 = 0 := by norm_num
    rw [h03, hasDerivAt_iff_tendsto]
    refine squeeze_zero (g := fun s : ℝ ↦ |s| ^ 3) (fun s ↦ by positivity) (fun s ↦ ?_) ?_
    · simp only [sub_zero, max_self, h04, smul_zero, Real.norm_eq_abs]
      by_cases hs : s ≤ 0
      · simp [max_eq_right hs, h04]
      · have hs_pos : 0 < s := lt_of_not_ge hs
        rw [max_eq_left hs_pos.le, abs_of_pos hs_pos, abs_of_pos (pow_pos hs_pos 4)]
        exact le_of_eq (by field_simp [hs_pos.ne'])
    · have hcont : Continuous (fun s : ℝ ↦ |s| ^ 3) := continuous_abs.pow 3
      simpa using (hcont.continuousAt (x := 0)).tendsto
  · have hev : (fun s : ℝ ↦ max s 0 ^ 4) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 4 := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      simp [max_eq_left (le_of_lt hs)]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t := by
      simpa using hasDerivAt_pow 4 t
    rw [max_eq_left ht.le]
    exact hd.congr_of_eventuallyEq hev

/-- Counterexample refuting trace majorization for `C¹`, nondecreasing, convex scalar functions
without matrix monotonicity of the derivative: there exist `f : ℝ → ℝ` with `ContDiff ℝ 1 f`,
`Monotone f`, and `ConvexOn ℝ Set.univ f`, together with `2 × 2` positive definite real symmetric
pairs `A, B` satisfying `Antitone A`, `∀ k, 0 ≤ A k`,
`∀ j, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k`, and `∑ k, A k = ∑ k, B k`, yet
`∑ k, traceFun f (B k) < ∑ k, traceFun f (A k)`. -/
theorem not_trace_majorization_unrepaired_quartic :
    ∃ (f : ℝ → ℝ) (A B : Fin 2 → selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ)),
      ContDiff ℝ 1 f ∧
        Monotone f ∧
        ConvexOn ℝ Set.univ f ∧
        Antitone A ∧
        (∀ k, (A k : Matrix (Fin 2) (Fin 2) ℝ).PosDef) ∧
        (∀ k, (B k : Matrix (Fin 2) (Fin 2) ℝ).PosDef) ∧
        (∀ k, 0 ≤ A k) ∧
        (∀ j : Fin 2, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k) ∧
        ∑ k : Fin 2, A k = ∑ k : Fin 2, B k ∧
        ∑ k : Fin 2, traceFun f (B k) < ∑ k : Fin 2, traceFun f (A k) := by
  let f : ℝ → ℝ := fun t ↦ max t 0 ^ 4
  have hf_diff : Differentiable ℝ f := fun t ↦ (hasDerivAt_max_zero_pow_four t).differentiableAt
  have hf_deriv : deriv f = fun t : ℝ ↦ 4 * max t 0 ^ 3 :=
    funext fun t ↦ (hasDerivAt_max_zero_pow_four t).deriv
  have hf_c1 : ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_deriv]
    refine ⟨hf_diff, ?_⟩
    rw [hf_deriv]
    exact continuous_const.mul ((continuous_id.max continuous_const).pow 3)
  have hf_mono : Monotone f := by
    refine monotone_of_deriv_nonneg hf_diff fun t ↦ ?_
    rw [hf_deriv]
    positivity
  have hf_deriv_mono : Monotone (deriv f) := by
    rw [hf_deriv]
    intro x y hxy
    have hmax : max x 0 ≤ max y 0 := max_le_max_right 0 hxy
    have hpow : max x 0 ^ 3 ≤ max y 0 ^ 3 :=
      pow_le_pow_left₀ (le_max_right x 0) hmax 3
    linarith
  have hf_conv : ConvexOn ℝ Set.univ f := hf_deriv_mono.convexOn_univ_of_deriv hf_diff
  let A₀m : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![210, 100], ![100, 110]]
  let A₁m : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![110, 100], ![100, 110]]
  let B₀m : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![211, 97], ![97, 119]]
  let B₁m : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![109, 103], ![103, 101]]
  have hA₀_sa : IsSelfAdjoint A₀m := by
    rw [← Matrix.isHermitian_iff_isSelfAdjoint]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₀m]
  have hA₁_sa : IsSelfAdjoint A₁m := by
    rw [← Matrix.isHermitian_iff_isSelfAdjoint]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₁m]
  have hB₀_sa : IsSelfAdjoint B₀m := by
    rw [← Matrix.isHermitian_iff_isSelfAdjoint]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₀m]
  have hB₁_sa : IsSelfAdjoint B₁m := by
    rw [← Matrix.isHermitian_iff_isSelfAdjoint]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₁m]
  let A : Fin 2 → selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := ![⟨A₀m, hA₀_sa⟩, ⟨A₁m, hA₁_sa⟩]
  let B : Fin 2 → selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := ![⟨B₀m, hB₀_sa⟩, ⟨B₁m, hB₁_sa⟩]
  have h2d_posDef : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ), M.IsHermitian →
      0 < M 0 0 → 0 < M 0 0 * M 1 1 - M 0 1 * M 1 0 → M.PosDef := by
    intro M hMH h00 hdet
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hMH, fun v hv ↦ ?_⟩
    have hsym : M 1 0 = M 0 1 := by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using congr_fun (congr_fun hMH.eq 0) 1
    rw [hsym] at hdet
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      rw [not_or, not_ne_iff, not_ne_iff] at h
      apply hv
      ext i; fin_cases i <;> simp [h]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hsym]
    have hid : M 0 0 * (v 0 * (M 0 0 * v 0 + M 0 1 * v 1) +
        v 1 * (M 0 1 * v 0 + M 1 1 * v 1)) =
        (M 0 0 * v 0 + M 0 1 * v 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 * M 0 1) * v 1 ^ 2 := by ring
    rcases hne with h0 | h1
    · by_cases h1 : v 1 = 0
      · rw [h1]
        have hsq : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
        nlinarith
      · have hsq : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
        have hnn : 0 ≤ (M 0 0 * v 0 + M 0 1 * v 1) ^ 2 := sq_nonneg _
        nlinarith
    · have hsq : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      have hnn : 0 ≤ (M 0 0 * v 0 + M 0 1 * v 1) ^ 2 := sq_nonneg _
      nlinarith
  have hA_pos : ∀ k : Fin 2, (A k : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    intro k
    fin_cases k
    · exact h2d_posDef A₀m (Matrix.isHermitian_iff_isSelfAdjoint.mpr hA₀_sa)
        (by simp [A₀m]) (by simp [A₀m]; norm_num)
    · exact h2d_posDef A₁m (Matrix.isHermitian_iff_isSelfAdjoint.mpr hA₁_sa)
        (by simp [A₁m]) (by simp [A₁m]; norm_num)
  have hB_pos : ∀ k : Fin 2, (B k : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    intro k
    fin_cases k
    · exact h2d_posDef B₀m (Matrix.isHermitian_iff_isSelfAdjoint.mpr hB₀_sa)
        (by simp [B₀m]) (by simp [B₀m]; norm_num)
    · exact h2d_posDef B₁m (Matrix.isHermitian_iff_isSelfAdjoint.mpr hB₁_sa)
        (by simp [B₁m]) (by simp [B₁m]; norm_num)
  have hanti : Antitone A := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hij ⊢
    · exact le_rfl
    · rw [selfAdjoint_le_iff_dotProduct_mulVec]
      intro v
      simp only [A, A₀m, A₁m, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct,
        Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply]
      nlinarith [sq_nonneg (v 0)]
    · exact absurd hij (by decide)
    · exact le_rfl
  have hA_nn : ∀ k : Fin 2, 0 ≤ A k := fun k ↦ by
    rw [selfAdjoint_le_iff_posSemidef]
    simpa only [AddSubgroup.coe_zero, sub_zero] using (hA_pos k).posSemidef
  have hsum_eq : ∑ k : Fin 2, A k = ∑ k : Fin 2, B k := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, A₀m, A₁m, B₀m, B₁m] <;> norm_num
  have hpref : ∀ j : Fin 2, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k := by
    intro j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [show Finset.Iic (0 : Fin 2) = {0} by decide, sum_singleton, sum_singleton,
        selfAdjoint_le_iff_dotProduct_mulVec]
      intro v
      simp only [A, B, A₀m, B₀m, Matrix.cons_val_zero, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one]
      have hsq : 0 ≤ (v 0 - 3 * v 1) ^ 2 := sq_nonneg _
      nlinarith
    · rw [show Finset.Iic (1 : Fin 2) = Finset.univ by decide, hsum_eq]
  have htrace_pow : ∀ (P : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ)),
      (P : Matrix (Fin 2) (Fin 2) ℝ).PosDef →
      traceFun f P = ((P : Matrix (Fin 2) (Fin 2) ℝ) ^ 4).trace := by
    intro P hP
    have hspec : P ∈ spectralSubset 2 (Set.Ioi 0) := by
      rwa [← posDefSymMatrix_eq_spectralSubset_Ioi, mem_posDefSymMatrix_iff]
    have hP_sa : IsSelfAdjoint (P : Matrix (Fin 2) (Fin 2) ℝ) := P.2
    rw [traceFun_apply]
    have hcongr : cfc f (P : Matrix (Fin 2) (Fin 2) ℝ) =
        cfc (fun t : ℝ ↦ t ^ 4) (P : Matrix (Fin 2) (Fin 2) ℝ) :=
      cfc_congr fun t ht ↦ by
        have ht_pos : 0 < t := mem_spectralSubset_iff.mp hspec ht
        simp [f, max_eq_left ht_pos.le]
    rw [hcongr, cfc_pow_id (R := ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) 4 hP_sa]
  refine ⟨f, A, B, hf_c1, hf_mono, hf_conv, hanti, hA_pos, hB_pos, hA_nn, hpref, hsum_eq, ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two, htrace_pow (B 0) (hB_pos 0),
    htrace_pow (B 1) (hB_pos 1), htrace_pow (A 0) (hA_pos 0), htrace_pow (A 1) (hA_pos 1)]
  have htrA : ((A 0 : Matrix (Fin 2) (Fin 2) ℝ) ^ 4).trace +
      ((A 1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 4).trace = 7408040000 := by
    simp [A, A₀m, A₁m, pow_succ, pow_zero, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    norm_num
  have htrB : ((B 0 : Matrix (Fin 2) (Fin 2) ℝ) ^ 4).trace +
      ((B 1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 4).trace = 7387840000 := by
    simp [B, B₀m, B₁m, pow_succ, pow_zero, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    norm_num
  linarith

/-- Spectral-interval prefix trace majorization: on an open convex set `s ⊆ ℝ`, if `f : ℝ → ℝ` is
`C¹`, nondecreasing, and convex on `s` with `N × N` matrix-monotone derivative `deriv f` on `s`,
then for any `A, B : Fin n → selfAdjoint (Matrix (Fin N) (Fin N) ℝ)` with spectra in `s`,
`Antitone A`, and `∀ j, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k`, one has
`∑ k ∈ Finset.Iic j, traceFun f (A k) ≤ ∑ k ∈ Finset.Iic j, traceFun f (B k)` for each
`j : Fin n`. -/
theorem traceFun_prefix_sum_le_of_spectralSubset {N n : ℕ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f s) (hf_mono : MonotoneOn f s) (hf_conv : ConvexOn ℝ s f)
    (hf_deriv : IsMatrixMonotoneOn N s (deriv f))
    {A B : Fin n → selfAdjoint (Matrix (Fin N) (Fin N) ℝ)}
    (hA_mem : ∀ k, A k ∈ spectralSubset N s) (hB_mem : ∀ k, B k ∈ spectralSubset N s)
    (hanti : Antitone A)
    (hpref : ∀ j : Fin n, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k) (j : Fin n) :
    ∑ k ∈ Finset.Iic j, traceFun f (A k) ≤ ∑ k ∈ Finset.Iic j, traceFun f (B k) := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let w : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
  have hw : IsProbWeight w := isProbWeight_def w |>.mpr
    ⟨fun _ ↦ inv_pos.mpr hn_real, by simp [w, mul_inv_cancel₀ hn_real.ne']⟩
  have hmaj : WeakLDownMajorized w A B := weakLDownMajorized_def w A B |>.mpr
    ⟨hw, hanti, fun m ↦ by
      simp only [w, ← Finset.smul_sum]
      exact smul_le_smul_of_nonneg_left (hpref m) (inv_nonneg.mpr hn_real.le)⟩
  have hscaled := hmaj.convexOn_prefix_le (isOpen_spectralSubset hs_open) hA_mem hB_mem
    (monotoneOn_traceFun_spectralSubset hf_mono)
    (convexOn_traceFun_spectralSubset hf_conv)
    (gateauxDifferentiableOn_traceFun_of_contDiffOn hs_open hs_conv hf_c1)
    ((isIsotoneDerivOn_traceFun_iff_isMatrixMonotoneOn_deriv hs_open hs_conv hf_c1).mpr hf_deriv)
    j
  simp only [w, smul_eq_mul, ← Finset.mul_sum] at hscaled
  exact le_of_mul_le_mul_left hscaled (inv_pos.mpr hn_real)

/-- Spectral-interval full-sum trace majorization: on an open convex set `s ⊆ ℝ`, if `f : ℝ → ℝ`
is `C¹`, nondecreasing, and convex on `s` with `N × N` matrix-monotone derivative `deriv f` on `s`,
then for any `A, B : Fin n → selfAdjoint (Matrix (Fin N) (Fin N) ℝ)` with spectra in `s`,
`Antitone A`, and `∀ j, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k`, one has
`∑ k, traceFun f (A k) ≤ ∑ k, traceFun f (B k)`. -/
theorem traceFun_sum_le_of_spectralSubset {N n : ℕ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f s) (hf_mono : MonotoneOn f s) (hf_conv : ConvexOn ℝ s f)
    (hf_deriv : IsMatrixMonotoneOn N s (deriv f))
    {A B : Fin n → selfAdjoint (Matrix (Fin N) (Fin N) ℝ)}
    (hA_mem : ∀ k, A k ∈ spectralSubset N s) (hB_mem : ∀ k, B k ∈ spectralSubset N s)
    (hanti : Antitone A)
    (hpref : ∀ j : Fin n, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k) :
    ∑ k : Fin n, traceFun f (A k) ≤ ∑ k : Fin n, traceFun f (B k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hIic : Finset.Iic last = Finset.univ := by
      ext k; have hk := k.isLt; simp only [mem_Iic, mem_univ, iff_true, Fin.le_def, last]; omega
    rw [← hIic]
    exact traceFun_prefix_sum_le_of_spectralSubset hs_open hs_conv hf_c1 hf_mono hf_conv hf_deriv
      hA_mem hB_mem hanti hpref last

private lemma inner_selfAdjoint_nonneg_of_nonneg {N : ℕ}
    {X Y : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ ⟪X, Y⟫_ℝ := by
  have hX_psd : (X : Matrix (Fin N) (Fin N) ℝ).PosSemidef := by
    simpa only [AddSubgroup.coe_zero, sub_zero] using selfAdjoint_le_iff_posSemidef.mp hX
  rw [inner_selfAdjoint_eq_trace]
  exact (posSemidef_iff_forall_posSemidef_trace_mul_nonneg hX_psd.isHermitian).mp hX_psd Y hY

private lemma abel_sum_Iic_selfAdjoint_ge {N n : ℕ}
    (L : Fin n → selfAdjoint (Matrix (Fin N) (Fin N) ℝ) →L[ℝ] ℝ)
    (d : Fin n → selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) (j : Fin n)
    (hpref : ∀ m : Fin n, m ≤ j → 0 ≤ ∑ k ∈ Finset.Iic m, d k)
    (hanti : ∀ i m : Fin n, i ≤ m → m ≤ j → OperatorConeLe (L m) (L i)) :
    L j (∑ k ∈ Finset.Iic j, d k) ≤ ∑ k ∈ Finset.Iic j, L k (d k) := by
  suffices ∀ (m : ℕ) (hm : m < n), ⟨m, hm⟩ ≤ j →
      L ⟨m, hm⟩ (∑ k ∈ Finset.Iic ⟨m, hm⟩, d k) ≤ ∑ k ∈ Finset.Iic ⟨m, hm⟩, L k (d k) from
    this j.val j.isLt le_rfl
  intro m
  induction m with
  | zero =>
    intro hm _
    have hIic : Finset.Iic (⟨0, hm⟩ : Fin n) = {⟨0, hm⟩} := by
      ext k; simp only [mem_Iic, mem_singleton, Fin.ext_iff, Fin.le_def]; omega
    rw [hIic, sum_singleton, sum_singleton]
  | succ m ih =>
    intro hm hle
    let m' : Fin n := ⟨m, Nat.lt_of_succ_lt hm⟩
    let m₁ : Fin n := ⟨m + 1, hm⟩
    have hm'_le_m₁ : m' ≤ m₁ := Fin.le_def.mpr (Nat.le_succ m)
    have hm'_le_j : m' ≤ j := hm'_le_m₁.trans hle
    have hnotmem : m₁ ∉ Finset.Iic m' := by
      simp only [mem_Iic, Fin.le_def, m', m₁]; omega
    have hIic : Finset.Iic m₁ = insert m₁ (Finset.Iic m') := by
      ext k; simp only [mem_Iic, mem_insert, Fin.ext_iff, Fin.le_def, m', m₁]; omega
    have hstep : L m₁ (∑ k ∈ Finset.Iic m', d k) ≤ L m' (∑ k ∈ Finset.Iic m', d k) :=
      operatorConeLe_def _ _ |>.mp (hanti m' m₁ hm'_le_m₁ hle) (hpref m' hm'_le_j)
    calc L m₁ (∑ k ∈ Finset.Iic m₁, d k)
        = L m₁ (d m₁ + ∑ k ∈ Finset.Iic m', d k) := by rw [hIic, sum_insert hnotmem]
      _ = L m₁ (d m₁) + L m₁ (∑ k ∈ Finset.Iic m', d k) := map_add _ _ _
      _ ≤ L m₁ (d m₁) + ∑ k ∈ Finset.Iic m', L k (d k) :=
          add_le_add_right (hstep.trans (ih _ hm'_le_j)) _
      _ = ∑ k ∈ Finset.Iic m₁, L k (d k) := by rw [hIic, sum_insert hnotmem]

/-- Prefix trace majorization for globally `C¹`, convex functions nondecreasing on `[0, ∞)`: if
`f : ℝ → ℝ` satisfies `ContDiff ℝ 1 f`, `MonotoneOn f (Set.Ici 0)`, `ConvexOn ℝ Set.univ f`, and
`IsMatrixMonotoneOn N Set.univ (deriv f)`, then for any
`A, B : Fin n → selfAdjoint (Matrix (Fin N) (Fin N) ℝ)` with `Antitone A`, `∀ k, 0 ≤ A k`, and
`∀ j, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k`, one has
`∑ k ∈ Finset.Iic j, traceFun f (A k) ≤ ∑ k ∈ Finset.Iic j, traceFun f (B k)` for each
`j : Fin n`. -/
theorem traceFun_prefix_sum_le_of_isMatrixMonotoneOn_deriv {N n : ℕ} {f : ℝ → ℝ}
    (hf_c1 : ContDiff ℝ 1 f) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_deriv : IsMatrixMonotoneOn N Set.univ (deriv f))
    {A B : Fin n → selfAdjoint (Matrix (Fin N) (Fin N) ℝ)}
    (hanti : Antitone A) (hA_nn : ∀ k, 0 ≤ A k)
    (hpref : ∀ j : Fin n, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k) (j : Fin n) :
    ∑ k ∈ Finset.Iic j, traceFun f (A k) ≤ ∑ k ∈ Finset.Iic j, traceFun f (B k) := by
  let Φ : selfAdjoint (Matrix (Fin N) (Fin N) ℝ) → ℝ := traceFun f
  have hΦ_conv : ConvexOn ℝ Set.univ Φ := convexOn_traceFun hf_conv
  have hΦ_diff : GateauxDifferentiableOn Φ Set.univ := by
    rw [← spectralSubset_univ N]
    exact gateauxDifferentiableOn_traceFun_of_contDiffOn isOpen_univ convex_univ hf_c1.contDiffOn
  have hΦ_iso : IsIsotoneDerivOn Φ Set.univ := by
    rw [← spectralSubset_univ N]
    exact (isIsotoneDerivOn_traceFun_iff_isMatrixMonotoneOn_deriv isOpen_univ convex_univ
      hf_c1.contDiffOn).mpr hf_deriv
  have hderiv_nn_Ioi : ∀ t : ℝ, 0 < t → 0 ≤ deriv f t := fun t ht ↦ by
    have hdiff_t : DifferentiableWithinAt ℝ f (Set.Ici 0) t :=
      (hf_c1.differentiable one_ne_zero t).differentiableWithinAt
    have hd_eq : derivWithin f (Set.Ici 0) t = deriv f t :=
      derivWithin_of_mem_nhds (Ici_mem_nhds ht)
    rw [← hd_eq]
    exact hf_mono.derivWithin_nonneg
  have hderiv_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ deriv f t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · have hcont : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf_c1).2
      have hseq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact ge_of_tendsto (hcont.continuousAt.tendsto.comp hseq)
        (Eventually.of_forall fun k ↦ hderiv_nn_Ioi _ (by positivity))
    · exact hderiv_nn_Ioi t hpos
  have hsubgrad : ∀ k ∈ Finset.Iic j,
      _root_.gateauxDeriv ℝ Φ (A k) (B k - A k) ≤ Φ (B k) - Φ (A k) := fun k _ ↦ by
    have hg := (omegaConvexOn_zero_iff_convexOn.mpr hΦ_conv).gateauxDeriv_add_omega_le_sub
      hΦ_diff (Set.mem_univ (A k)) (Set.mem_univ (B k))
    simpa using hg
  have habel := abel_sum_Iic_selfAdjoint_ge (fun k ↦ _root_.gateauxDeriv ℝ Φ (A k))
    (fun k ↦ B k - A k) j
    (fun m _ ↦ by rw [Finset.sum_sub_distrib]; exact sub_nonneg.mpr (hpref m))
    (fun i m him _ ↦ isIsotoneDerivOn_def Φ Set.univ |>.mp hΦ_iso
      (Set.mem_univ _) (Set.mem_univ _) (hanti him))
  have htail_nn : 0 ≤ _root_.gateauxDeriv ℝ Φ (A j) (∑ k ∈ Finset.Iic j, (B k - A k)) := by
    rw [gateauxDeriv_traceFun_apply hf_c1 (A j) (∑ k ∈ Finset.Iic j, (B k - A k))]
    have hAj_psd : (A j : Matrix (Fin N) (Fin N) ℝ).PosSemidef := by
      simpa only [AddSubgroup.coe_zero, sub_zero] using selfAdjoint_le_iff_posSemidef.mp (hA_nn j)
    have hcfc_nn : 0 ≤ cfc (deriv f) (A j : Matrix (Fin N) (Fin N) ℝ) := by
      refine cfc_nonneg fun t ht ↦ hderiv_nn t ?_
      rw [hAj_psd.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
      obtain ⟨i, rfl⟩ := ht
      exact hAj_psd.eigenvalues_nonneg i
    have hcfc_psd : (cfc (deriv f) (A j : Matrix (Fin N) (Fin N) ℝ)).PosSemidef :=
      Matrix.LE.le.posSemidef hcfc_nn
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Iic j, (B k - A k) := by
      rw [Finset.sum_sub_distrib]; exact sub_nonneg.mpr (hpref j)
    exact (posSemidef_iff_forall_posSemidef_trace_mul_nonneg hcfc_psd.isHermitian).mp hcfc_psd _
      hsum_nn
  have hsum_subgrad := Finset.sum_le_sum hsubgrad
  rw [Finset.sum_sub_distrib] at hsum_subgrad
  exact sub_nonneg.mp (htail_nn.trans (habel.trans hsum_subgrad))

/-- Full-sum trace majorization for globally `C¹`, convex functions nondecreasing on `[0, ∞)`:
if `f : ℝ → ℝ` satisfies `ContDiff ℝ 1 f`, `MonotoneOn f (Set.Ici 0)`, `ConvexOn ℝ Set.univ f`,
and `IsMatrixMonotoneOn N Set.univ (deriv f)`, then for any
`A, B : Fin n → selfAdjoint (Matrix (Fin N) (Fin N) ℝ)` with `Antitone A`, `∀ k, 0 ≤ A k`, and
`∀ j, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k`, one has
`∑ k, traceFun f (A k) ≤ ∑ k, traceFun f (B k)`. -/
theorem traceFun_sum_le_of_isMatrixMonotoneOn_deriv {N n : ℕ} {f : ℝ → ℝ}
    (hf_c1 : ContDiff ℝ 1 f) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_deriv : IsMatrixMonotoneOn N Set.univ (deriv f))
    {A B : Fin n → selfAdjoint (Matrix (Fin N) (Fin N) ℝ)}
    (hanti : Antitone A) (hA_nn : ∀ k, 0 ≤ A k)
    (hpref : ∀ j : Fin n, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k) :
    ∑ k : Fin n, traceFun f (A k) ≤ ∑ k : Fin n, traceFun f (B k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hIic : Finset.Iic last = Finset.univ := by
      ext k; have hk := k.isLt; simp only [mem_Iic, mem_univ, iff_true, Fin.le_def, last]; omega
    rw [← hIic]
    exact traceFun_prefix_sum_le_of_isMatrixMonotoneOn_deriv hf_c1 hf_mono hf_conv hf_deriv hanti
      hA_nn hpref last

/-- Prefix trace majorization under global monotonicity: if `f : ℝ → ℝ` satisfies `ContDiff ℝ 1 f`,
`Monotone f`, `ConvexOn ℝ Set.univ f`, and `IsMatrixMonotoneOn N Set.univ (deriv f)`, then
`Antitone A` and `∀ j, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k` imply
`∑ k ∈ Finset.Iic j, traceFun f (A k) ≤ ∑ k ∈ Finset.Iic j, traceFun f (B k)` for each
`j : Fin n`, without requiring `0 ≤ A k`. -/
theorem traceFun_prefix_sum_le_of_monotone {N n : ℕ} {f : ℝ → ℝ}
    (hf_c1 : ContDiff ℝ 1 f) (hf_mono : Monotone f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_deriv : IsMatrixMonotoneOn N Set.univ (deriv f))
    {A B : Fin n → selfAdjoint (Matrix (Fin N) (Fin N) ℝ)}
    (hanti : Antitone A)
    (hpref : ∀ j : Fin n, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k) (j : Fin n) :
    ∑ k ∈ Finset.Iic j, traceFun f (A k) ≤ ∑ k ∈ Finset.Iic j, traceFun f (B k) :=
  traceFun_prefix_sum_le_of_spectralSubset isOpen_univ convex_univ hf_c1.contDiffOn
    (hf_mono.monotoneOn Set.univ) hf_conv hf_deriv
    (fun _ ↦ by rw [spectralSubset_univ]; trivial)
    (fun _ ↦ by rw [spectralSubset_univ]; trivial) hanti hpref j

/-- Full-sum trace majorization under global monotonicity: if `f : ℝ → ℝ` satisfies
`ContDiff ℝ 1 f`, `Monotone f`, `ConvexOn ℝ Set.univ f`, and
`IsMatrixMonotoneOn N Set.univ (deriv f)`, then `Antitone A` and
`∀ j, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k` imply
`∑ k, traceFun f (A k) ≤ ∑ k, traceFun f (B k)`, without requiring `0 ≤ A k`. -/
theorem traceFun_sum_le_of_monotone {N n : ℕ} {f : ℝ → ℝ}
    (hf_c1 : ContDiff ℝ 1 f) (hf_mono : Monotone f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_deriv : IsMatrixMonotoneOn N Set.univ (deriv f))
    {A B : Fin n → selfAdjoint (Matrix (Fin N) (Fin N) ℝ)}
    (hanti : Antitone A)
    (hpref : ∀ j : Fin n, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k) :
    ∑ k : Fin n, traceFun f (A k) ≤ ∑ k : Fin n, traceFun f (B k) :=
  traceFun_sum_le_of_spectralSubset isOpen_univ convex_univ hf_c1.contDiffOn
    (hf_mono.monotoneOn Set.univ) hf_conv hf_deriv
    (fun _ ↦ by rw [spectralSubset_univ]; trivial)
    (fun _ ↦ by rw [spectralSubset_univ]; trivial) hanti hpref

private lemma abel_sum_Iic_inner_ge {N n : ℕ}
    (A d : Fin n → selfAdjoint (Matrix (Fin N) (Fin N) ℝ))
    (hanti : Antitone A) (hpref : ∀ m : Fin n, 0 ≤ ∑ k ∈ Finset.Iic m, d k) (j : Fin n) :
    ⟪A j, ∑ k ∈ Finset.Iic j, d k⟫_ℝ ≤ ∑ k ∈ Finset.Iic j, ⟪A k, d k⟫_ℝ := by
  suffices ∀ (m : ℕ) (hm : m < n),
      ⟪A ⟨m, hm⟩, ∑ k ∈ Finset.Iic ⟨m, hm⟩, d k⟫_ℝ ≤
        ∑ k ∈ Finset.Iic ⟨m, hm⟩, ⟪A k, d k⟫_ℝ from
    this j.val j.isLt
  intro m
  induction m with
  | zero =>
    intro hm
    have hIic : Finset.Iic (⟨0, hm⟩ : Fin n) = {⟨0, hm⟩} := by
      ext k; simp only [mem_Iic, mem_singleton, Fin.ext_iff, Fin.le_def]; omega
    rw [hIic, sum_singleton, sum_singleton]
  | succ m ih =>
    intro hm
    let m' : Fin n := ⟨m, Nat.lt_of_succ_lt hm⟩
    let m₁ : Fin n := ⟨m + 1, hm⟩
    have hm'_le_m₁ : m' ≤ m₁ := Fin.le_def.mpr (Nat.le_succ m)
    have hnotmem : m₁ ∉ Finset.Iic m' := by
      simp only [mem_Iic, Fin.le_def, m', m₁]; omega
    have hIic : Finset.Iic m₁ = insert m₁ (Finset.Iic m') := by
      ext k; simp only [mem_Iic, mem_insert, Fin.ext_iff, Fin.le_def, m', m₁]; omega
    have hstep : ⟪A m₁, ∑ k ∈ Finset.Iic m', d k⟫_ℝ ≤ ⟪A m', ∑ k ∈ Finset.Iic m', d k⟫_ℝ := by
      have hnn := inner_selfAdjoint_nonneg_of_nonneg (sub_nonneg.mpr (hanti hm'_le_m₁)) (hpref m')
      rw [inner_sub_left] at hnn
      linarith
    calc ⟪A m₁, ∑ k ∈ Finset.Iic m₁, d k⟫_ℝ
        = ⟪A m₁, d m₁ + ∑ k ∈ Finset.Iic m', d k⟫_ℝ := by rw [hIic, sum_insert hnotmem]
      _ = ⟪A m₁, d m₁⟫_ℝ + ⟪A m₁, ∑ k ∈ Finset.Iic m', d k⟫_ℝ := inner_add_right _ _ _
      _ ≤ ⟪A m₁, d m₁⟫_ℝ + ∑ k ∈ Finset.Iic m', ⟪A k, d k⟫_ℝ :=
          add_le_add_right (hstep.trans (ih _)) _
      _ = ∑ k ∈ Finset.Iic m₁, ⟪A k, d k⟫_ℝ := by rw [hIic, sum_insert hnotmem]

/-- **Strengthened Petz–Chung quadratic trace inequality (prefix version)**: for all `N, n : ℕ`
and any `A, B : Fin n → selfAdjoint (Matrix (Fin N) (Fin N) ℝ)` with `Antitone A`,
`∀ k, 0 ≤ A k`, and `∀ j, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k`,
`∑ k ∈ Finset.Iic j, (Tr((A k) ^ 2) + ‖A k - B k‖ ^ 2) ≤ ∑ k ∈ Finset.Iic j, Tr((B k) ^ 2)`
for every `j : Fin n`. -/
theorem petz_chung_trace_sq_prefix_le {N n : ℕ}
    {A B : Fin n → selfAdjoint (Matrix (Fin N) (Fin N) ℝ)}
    (hanti : Antitone A) (hA_nn : ∀ k, 0 ≤ A k)
    (hpref : ∀ j : Fin n, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k) (j : Fin n) :
    ∑ k ∈ Finset.Iic j, (((A k : Matrix (Fin N) (Fin N) ℝ) ^ 2).trace + ‖A k - B k‖ ^ 2) ≤
      ∑ k ∈ Finset.Iic j, ((B k : Matrix (Fin N) (Fin N) ℝ) ^ 2).trace := by
  have htr_sq : ∀ X : selfAdjoint (Matrix (Fin N) (Fin N) ℝ),
      ((X : Matrix (Fin N) (Fin N) ℝ) ^ 2).trace = ‖X‖ ^ 2 := fun X ↦ by
    rw [norm_sq_selfAdjoint_eq_trace_sq, sq]
  have hid : ∀ k : Fin n,
      ((B k : Matrix (Fin N) (Fin N) ℝ) ^ 2).trace -
        (((A k : Matrix (Fin N) (Fin N) ℝ) ^ 2).trace + ‖A k - B k‖ ^ 2) =
        2 * ⟪A k, B k - A k⟫_ℝ := fun k ↦ by
    rw [htr_sq (B k), htr_sq (A k), norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  have habel := abel_sum_Iic_inner_ge A (fun k ↦ B k - A k) hanti
    (fun m ↦ by rw [Finset.sum_sub_distrib]; exact sub_nonneg.mpr (hpref m)) j
  have htail : 0 ≤ ⟪A j, ∑ k ∈ Finset.Iic j, (B k - A k)⟫_ℝ := by
    refine inner_selfAdjoint_nonneg_of_nonneg (hA_nn j) ?_
    rw [Finset.sum_sub_distrib]
    exact sub_nonneg.mpr (hpref j)
  have hsum_id : ∑ k ∈ Finset.Iic j, ((B k : Matrix (Fin N) (Fin N) ℝ) ^ 2).trace -
      ∑ k ∈ Finset.Iic j, (((A k : Matrix (Fin N) (Fin N) ℝ) ^ 2).trace + ‖A k - B k‖ ^ 2) =
      2 * ∑ k ∈ Finset.Iic j, ⟪A k, B k - A k⟫_ℝ := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hid k
  linarith

/-- **Petz–Chung quadratic trace inequality**: for all `N, n : ℕ` and any
`A, B : Fin n → selfAdjoint (Matrix (Fin N) (Fin N) ℝ)` with `Antitone A`, `∀ k, 0 ≤ A k`, and
`∀ j, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k`,
`∑ k, Tr((A k) ^ 2) ≤ ∑ k, Tr((B k) ^ 2)`. -/
theorem petz_chung_trace_sq_le {N n : ℕ}
    {A B : Fin n → selfAdjoint (Matrix (Fin N) (Fin N) ℝ)}
    (hanti : Antitone A) (hA_nn : ∀ k, 0 ≤ A k)
    (hpref : ∀ j : Fin n, ∑ k ∈ Finset.Iic j, A k ≤ ∑ k ∈ Finset.Iic j, B k) :
    ∑ k : Fin n, ((A k : Matrix (Fin N) (Fin N) ℝ) ^ 2).trace ≤
      ∑ k : Fin n, ((B k : Matrix (Fin N) (Fin N) ℝ) ^ 2).trace := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hIic : Finset.Iic last = Finset.univ := by
      ext k; have hk := k.isLt; simp only [mem_Iic, mem_univ, iff_true, Fin.le_def, last]; omega
    have hpref_sq := petz_chung_trace_sq_prefix_le hanti hA_nn hpref last
    rw [hIic] at hpref_sq
    exact (Finset.sum_le_sum fun k _ ↦ le_add_of_nonneg_right (sq_nonneg ‖A k - B k‖)).trans
      hpref_sq

end MatrixTraceMajorization

/-! ### 2. Section 5 Remark 7: multiplicative parallelogram law for commuting pairs -/

section MultiplicativeParallelogram

/-- If `P, Q ∈ Matrix (Fin N) (Fin N) ℝ` are positive definite and commute, then `P * Q` is
positive definite (in particular symmetric) and
`cfc Real.log (P * Q) = cfc Real.log P + cfc Real.log Q`. -/
theorem posDef_mul_and_cfc_log_of_commute {N : ℕ} {P Q : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hcomm : Commute P Q) :
    (P * Q).PosDef ∧ cfc Real.log (P * Q) = cfc Real.log P + cfc Real.log Q := by
  have hlog_comm : Commute (cfc Real.log P) (cfc Real.log Q) :=
    ((hcomm.cfc_real Real.log).symm.cfc_real Real.log).symm
  let X : Matrix (Fin N) (Fin N) ℝ := cfc Real.log P + cfc Real.log Q
  have hX_herm : X.IsHermitian :=
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log P)).add
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log Q))
  have hexp : NormedSpace.exp X = P * Q := by
    rw [show X = cfc Real.log P + cfc Real.log Q from rfl,
      Matrix.exp_add_of_commute _ _ hlog_comm, hP.exp_cfc_log, hQ.exp_cfc_log]
  refine ⟨hexp ▸ hX_herm.posDef_exp, ?_⟩
  rw [← hexp, hX_herm.cfc_log_exp]

/-- Loewner logarithm order and log-sum identity for commuting symmetric pairs: if
`A₁, A₂, B₁, B₂ : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)` satisfy
`(B₂ : Matrix (Fin N) (Fin N) ℝ).PosDef`, `B₂ ≤ A₂ ≤ A₁ ≤ B₁`, `Commute A₁ A₂`,
`Commute B₁ B₂`, and `CFC.sqrt (A₁ * A₂) = CFC.sqrt (B₁ * B₂)` in `Matrix (Fin N) (Fin N) ℝ`,
then `A₁ * A₂ = B₁ * B₂`,
`cfc Real.log B₂ ≤ cfc Real.log A₂ ≤ cfc Real.log A₁ ≤ cfc Real.log B₁`, and
`cfc Real.log A₁ + cfc Real.log A₂ = cfc Real.log B₁ + cfc Real.log B₂`. -/
theorem posDef_commute_cfc_log_order_and_add {N : ℕ}
    {A₁ A₂ B₁ B₂ : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)}
    (hB₂ : (B₂ : Matrix (Fin N) (Fin N) ℝ).PosDef)
    (hB₂A₂ : B₂ ≤ A₂) (hA₂A₁ : A₂ ≤ A₁) (hA₁B₁ : A₁ ≤ B₁)
    (hcommA : Commute (A₁ : Matrix (Fin N) (Fin N) ℝ) (A₂ : Matrix (Fin N) (Fin N) ℝ))
    (hcommB : Commute (B₁ : Matrix (Fin N) (Fin N) ℝ) (B₂ : Matrix (Fin N) (Fin N) ℝ))
    (hsqrt : CFC.sqrt ((A₁ : Matrix (Fin N) (Fin N) ℝ) * (A₂ : Matrix (Fin N) (Fin N) ℝ)) =
      CFC.sqrt ((B₁ : Matrix (Fin N) (Fin N) ℝ) * (B₂ : Matrix (Fin N) (Fin N) ℝ))) :
    (A₁ : Matrix (Fin N) (Fin N) ℝ) * (A₂ : Matrix (Fin N) (Fin N) ℝ) =
        (B₁ : Matrix (Fin N) (Fin N) ℝ) * (B₂ : Matrix (Fin N) (Fin N) ℝ) ∧
      cfc Real.log (B₂ : Matrix (Fin N) (Fin N) ℝ) ≤
        cfc Real.log (A₂ : Matrix (Fin N) (Fin N) ℝ) ∧
      cfc Real.log (A₂ : Matrix (Fin N) (Fin N) ℝ) ≤
        cfc Real.log (A₁ : Matrix (Fin N) (Fin N) ℝ) ∧
      cfc Real.log (A₁ : Matrix (Fin N) (Fin N) ℝ) ≤
        cfc Real.log (B₁ : Matrix (Fin N) (Fin N) ℝ) ∧
      cfc Real.log (A₁ : Matrix (Fin N) (Fin N) ℝ) +
          cfc Real.log (A₂ : Matrix (Fin N) (Fin N) ℝ) =
        cfc Real.log (B₁ : Matrix (Fin N) (Fin N) ℝ) +
          cfc Real.log (B₂ : Matrix (Fin N) (Fin N) ℝ) := by
  have hA₂ : (A₂ : Matrix (Fin N) (Fin N) ℝ).PosDef := posDef_of_le hB₂ hB₂A₂
  have hA₁ : (A₁ : Matrix (Fin N) (Fin N) ℝ).PosDef := posDef_of_le hA₂ hA₂A₁
  have hB₁ : (B₁ : Matrix (Fin N) (Fin N) ℝ).PosDef := posDef_of_le hA₁ hA₁B₁
  obtain ⟨hMA_pos, hMA_log⟩ := posDef_mul_and_cfc_log_of_commute hA₁ hA₂ hcommA
  obtain ⟨hMB_pos, hMB_log⟩ := posDef_mul_and_cfc_log_of_commute hB₁ hB₂ hcommB
  have hsq_sqrt : ∀ {M : Matrix (Fin N) (Fin N) ℝ}, M.PosDef → CFC.sqrt M * CFC.sqrt M = M := by
    intro M hM
    have hpsd : (CFC.sqrt M).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)
    have htr : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hpsd.isHermitian.eq
    have h := hM.posSemidef.sqrt_mul_transpose_sqrt
    rwa [htr] at h
  have hprod_eq : (A₁ : Matrix (Fin N) (Fin N) ℝ) * (A₂ : Matrix (Fin N) (Fin N) ℝ) =
      (B₁ : Matrix (Fin N) (Fin N) ℝ) * (B₂ : Matrix (Fin N) (Fin N) ℝ) := by
    rw [← hsq_sqrt hMA_pos, hsqrt, hsq_sqrt hMB_pos]
  have hmem : ∀ {P : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)},
      (P : Matrix (Fin N) (Fin N) ℝ).PosDef → P ∈ spectralSubset N (Set.Ioi 0) := by
    intro P hP
    rwa [← posDefSymMatrix_eq_spectralSubset_Ioi, mem_posDefSymMatrix_iff]
  have hlog_mono := isMatrixMonotoneOn_def N (Set.Ioi 0) Real.log |>.mp
    ((isOperatorMonotoneOn_def (Set.Ioi 0) Real.log |>.mp isOperatorMonotoneOn_log) N)
  refine ⟨hprod_eq, hlog_mono (hmem hB₂) (hmem hA₂) hB₂A₂,
    hlog_mono (hmem hA₂) (hmem hA₁) hA₂A₁,
    hlog_mono (hmem hA₁) (hmem hB₁) hA₁B₁, ?_⟩
  rw [← hMA_log, hprod_eq, hMB_log]

private lemma toEuclideanLin_mul_apply {N : ℕ} (P Q : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    Matrix.toEuclideanLin (P * Q) v = Matrix.toEuclideanLin P (Matrix.toEuclideanLin Q v) := by
  ext k
  exact (congr_fun (Matrix.mulVec_mulVec v.ofLp P Q) k).symm

private lemma isSymmetric_toEuclideanLin_of_isHermitian {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsHermitian) : (Matrix.toEuclideanLin P).IsSymmetric := by
  intro x y
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  change y.ofLp ⬝ᵥ (P *ᵥ x.ofLp) = (P *ᵥ y.ofLp) ⬝ᵥ x.ofLp
  have htr : Pᵀ = P := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.eq
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, htr, dotProduct_comm]

private lemma inner_eigenspace_eq_diagonalization_inner {N : ℕ}
    {T : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)} (hT : T.IsSymmetric)
    (μ : Module.End.Eigenvalues T) (w : Module.End.eigenspace T μ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ⟪(w : EuclideanSpace ℝ (Fin N)), x⟫_ℝ = ⟪w, hT.diagonalization x μ⟫_ℝ := by
  have hx : x = ∑ ν : Module.End.Eigenvalues T,
      (hT.diagonalization x ν : EuclideanSpace ℝ (Fin N)) := by
    conv_lhs => rw [← hT.diagonalization.symm_apply_apply x, hT.diagonalization_symm_apply]
  conv_lhs => rw [hx]
  rw [inner_sum, Finset.sum_eq_single μ]
  · exact (Submodule.coe_inner (Module.End.eigenspace T μ) w (hT.diagonalization x μ)).symm
  · intro ν _ hνμ
    exact hT.orthogonalFamily_eigenspaces' hνμ.symm w (hT.diagonalization x ν)
  · intro hμ
    exact absurd (Finset.mem_univ μ) hμ

private lemma trace_eq_sum_eigenspaces_of_eigenbases {N : ℕ}
    {T : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)} (hT : T.IsSymmetric)
    {S : Matrix (Fin N) (Fin N) ℝ}
    (hinv : ∀ (μ : Module.End.Eigenvalues T),
      ∀ v ∈ Module.End.eigenspace T μ, Matrix.toEuclideanLin S v ∈ Module.End.eigenspace T μ)
    {d : Module.End.Eigenvalues T → ℕ}
    (b : ∀ μ : Module.End.Eigenvalues T,
      OrthonormalBasis (Fin (d μ)) ℝ (Module.End.eigenspace T μ))
    (γ : ∀ μ : Module.End.Eigenvalues T, Fin (d μ) → ℝ)
    (heig : ∀ (μ : Module.End.Eigenvalues T) (j : Fin (d μ)),
      (Matrix.toEuclideanLin S).restrict (hinv μ) (b μ j) = γ μ j • b μ j) :
    S.trace = ∑ μ : Module.End.Eigenvalues T, ∑ j : Fin (d μ), γ μ j := by
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ EuclideanSpace.single i 1
  have htr : S.trace = ∑ i : Fin N, ⟪Matrix.toEuclideanLin S (e i), e i⟫_ℝ := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change S i i = (e i).ofLp ⬝ᵥ (S *ᵥ (e i).ofLp)
    simp [e, dotProduct, Matrix.mulVec]
  have hquad : ∀ x : EuclideanSpace ℝ (Fin N),
      ⟪Matrix.toEuclideanLin S x, x⟫_ℝ =
        ∑ μ : Module.End.Eigenvalues T,
          ∑ j : Fin (d μ), γ μ j * ‖(b μ).repr (hT.diagonalization x μ) j‖ ^ 2 := by
    intro x
    have hx : x = ∑ μ : Module.End.Eigenvalues T,
        (hT.diagonalization x μ : EuclideanSpace ℝ (Fin N)) := by
      conv_lhs => rw [← hT.diagonalization.symm_apply_apply x, hT.diagonalization_symm_apply]
    have hSx : Matrix.toEuclideanLin S x =
        ∑ μ : Module.End.Eigenvalues T,
          Matrix.toEuclideanLin S (hT.diagonalization x μ : EuclideanSpace ℝ (Fin N)) := by
      conv_lhs => rw [hx]
      rw [map_sum]
    have hdecomp : ⟪Matrix.toEuclideanLin S x, x⟫_ℝ =
        ∑ μ : Module.End.Eigenvalues T,
          ⟪(Matrix.toEuclideanLin S).restrict (hinv μ) (hT.diagonalization x μ),
            hT.diagonalization x μ⟫_ℝ := by
      rw [hSx, sum_inner]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have hcoe : Matrix.toEuclideanLin S (hT.diagonalization x μ : EuclideanSpace ℝ (Fin N)) =
          (((Matrix.toEuclideanLin S).restrict (hinv μ) (hT.diagonalization x μ)) :
            EuclideanSpace ℝ (Fin N)) := rfl
      rw [hcoe, inner_eigenspace_eq_diagonalization_inner hT μ]
    rw [hdecomp]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hsum := LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis
      ((Matrix.toEuclideanLin S).restrict (hinv μ)) (b μ) (heig μ) (hT.diagonalization x μ)
    rwa [RCLike.re_to_real] at hsum
  have hparseval : ∀ y : EuclideanSpace ℝ (Fin N),
      ∑ i : Fin N, ⟪y, e i⟫_ℝ ^ 2 = ‖y‖ ^ 2 := fun y ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hyi : ⟪y, e i⟫_ℝ = y.ofLp i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (e i).ofLp ⬝ᵥ y.ofLp = y.ofLp i
      simp [e, dotProduct]
    rw [hyi, Real.norm_eq_abs, sq_abs]
  rw [htr]
  simp_rw [hquad]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  have hunit : ∑ i : Fin N, ‖(b μ).repr (hT.diagonalization (e i) μ) j‖ ^ 2 = 1 := by
    have hterm : ∀ i : Fin N,
        ‖(b μ).repr (hT.diagonalization (e i) μ) j‖ ^ 2 =
          ⟪(b μ j : EuclideanSpace ℝ (Fin N)), e i⟫_ℝ ^ 2 := fun i ↦ by
      have hrepr : ((b μ).repr (hT.diagonalization (e i) μ)).ofLp j =
          ⟪b μ j, hT.diagonalization (e i) μ⟫_ℝ := (b μ).repr_apply_apply _ j
      change ‖((b μ).repr (hT.diagonalization (e i) μ)).ofLp j‖ ^ 2 = _
      rw [hrepr, ← inner_eigenspace_eq_diagonalization_inner hT μ (b μ j) (e i),
        Real.norm_eq_abs, sq_abs]
    simp_rw [hterm]
    rw [hparseval, Submodule.norm_coe, (b μ).orthonormal.1 j, one_pow]
  rw [hunit, mul_one]

private lemma convex_two_point_sum_le {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {s₁ s₂ t₁ t₂ : ℝ} (ht₂s₁ : t₂ ≤ s₁) (hs₁t₁ : s₁ ≤ t₁) (hsum : s₁ + s₂ = t₁ + t₂) :
    g s₁ + g s₂ ≤ g t₁ + g t₂ := by
  have ht₂t₁ : t₂ ≤ t₁ := ht₂s₁.trans hs₁t₁
  rcases eq_or_lt_of_le ht₂t₁ with heq | hlt
  · have hs₁ : s₁ = t₁ := by linarith
    have hs₂ : s₂ = t₂ := by linarith
    rw [hs₁, hs₂]
  · let θ : ℝ := (s₁ - t₂) / (t₁ - t₂)
    have hden : 0 < t₁ - t₂ := sub_pos.mpr hlt
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht₂s₁) hden.le
    have h1θ0 : 0 ≤ 1 - θ := by
      have : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
      linarith
    have hs₁_eq : θ * t₁ + (1 - θ) * t₂ = s₁ := by
      dsimp only [θ]; field_simp [hden.ne']; ring
    have hs₂_eq : (1 - θ) * t₁ + θ * t₂ = s₂ := by
      have : s₂ = t₁ + t₂ - s₁ := by linarith
      rw [this, ← hs₁_eq]; ring
    have h1 := hg.2 (Set.mem_univ t₁) (Set.mem_univ t₂) hθ0 h1θ0 (by ring)
    have h2 := hg.2 (Set.mem_univ t₁) (Set.mem_univ t₂) h1θ0 hθ0 (by ring)
    simp only [smul_eq_mul] at h1 h2
    rw [hs₁_eq] at h1
    rw [hs₂_eq] at h2
    linarith

/-- **Multiplicative generalized parallelogram trace inequality**: for
`A₁, A₂, B₁, B₂ : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)` with
`(B₂ : Matrix (Fin N) (Fin N) ℝ).PosDef`, `B₂ ≤ A₂ ≤ A₁ ≤ B₁`, `Commute A₁ A₂`,
`Commute B₁ B₂`, and `CFC.sqrt (A₁ * A₂) = CFC.sqrt (B₁ * B₂)` in `Matrix (Fin N) (Fin N) ℝ`,
every `f : ℝ → ℝ` such that `t ↦ f (Real.exp t)` is convex on `ℝ` (without assuming `f` is `C¹`
or monotone) satisfies `traceFun f A₁ + traceFun f A₂ ≤ traceFun f B₁ + traceFun f B₂`. -/
theorem traceFun_add_le_of_posDef_commute_sqrt_eq {N : ℕ}
    {A₁ A₂ B₁ B₂ : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)}
    (hB₂ : (B₂ : Matrix (Fin N) (Fin N) ℝ).PosDef)
    (hB₂A₂ : B₂ ≤ A₂) (hA₂A₁ : A₂ ≤ A₁) (hA₁B₁ : A₁ ≤ B₁)
    (hcommA : Commute (A₁ : Matrix (Fin N) (Fin N) ℝ) (A₂ : Matrix (Fin N) (Fin N) ℝ))
    (hcommB : Commute (B₁ : Matrix (Fin N) (Fin N) ℝ) (B₂ : Matrix (Fin N) (Fin N) ℝ))
    (hsqrt : CFC.sqrt ((A₁ : Matrix (Fin N) (Fin N) ℝ) * (A₂ : Matrix (Fin N) (Fin N) ℝ)) =
      CFC.sqrt ((B₁ : Matrix (Fin N) (Fin N) ℝ) * (B₂ : Matrix (Fin N) (Fin N) ℝ)))
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ f (Real.exp t))) :
    traceFun f A₁ + traceFun f A₂ ≤ traceFun f B₁ + traceFun f B₂ := by
  have hA₂ : (A₂ : Matrix (Fin N) (Fin N) ℝ).PosDef := posDef_of_le hB₂ hB₂A₂
  have hA₁ : (A₁ : Matrix (Fin N) (Fin N) ℝ).PosDef := posDef_of_le hA₂ hA₂A₁
  have hB₁ : (B₁ : Matrix (Fin N) (Fin N) ℝ).PosDef := posDef_of_le hA₁ hA₁B₁
  have hprod_eq :=
    (posDef_commute_cfc_log_order_and_add hB₂ hB₂A₂ hA₂A₁ hA₁B₁ hcommA hcommB hsqrt).1
  obtain ⟨hM_pos, _⟩ := posDef_mul_and_cfc_log_of_commute hA₁ hA₂ hcommA
  let M : Matrix (Fin N) (Fin N) ℝ :=
    (A₁ : Matrix (Fin N) (Fin N) ℝ) * (A₂ : Matrix (Fin N) (Fin N) ℝ)
  let T : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) := Matrix.toEuclideanLin M
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_of_isHermitian hM_pos.isHermitian
  have hcomm_lin : ∀ {P : Matrix (Fin N) (Fin N) ℝ}, Commute P M →
      ∀ (μ : Module.End.Eigenvalues T),
      ∀ v ∈ Module.End.eigenspace T μ, Matrix.toEuclideanLin P v ∈ Module.End.eigenspace T μ := by
    intro P hPM μ v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change Matrix.toEuclideanLin M (Matrix.toEuclideanLin P v) = (μ : ℝ) • Matrix.toEuclideanLin P v
    rw [← toEuclideanLin_mul_apply, ← hPM.eq, toEuclideanLin_mul_apply]
    change Matrix.toEuclideanLin P (T v) = _
    rw [hv, map_smul]
  have hcomm_A₁M : Commute (A₁ : Matrix (Fin N) (Fin N) ℝ) M :=
    (Commute.refl (A₁ : Matrix (Fin N) (Fin N) ℝ)).mul_right hcommA
  have hcomm_B₁M : Commute (B₁ : Matrix (Fin N) (Fin N) ℝ) M := by
    change Commute (B₁ : Matrix (Fin N) (Fin N) ℝ)
      ((A₁ : Matrix (Fin N) (Fin N) ℝ) * (A₂ : Matrix (Fin N) (Fin N) ℝ))
    rw [hprod_eq]
    exact (Commute.refl (B₁ : Matrix (Fin N) (Fin N) ℝ)).mul_right hcommB
  have hinv_A₁ := hcomm_lin hcomm_A₁M
  have hinv_B₁ := hcomm_lin hcomm_B₁M
  have hA₁_sym : (Matrix.toEuclideanLin (A₁ : Matrix (Fin N) (Fin N) ℝ)).IsSymmetric :=
    isSymmetric_toEuclideanLin_of_isHermitian hA₁.isHermitian
  have hB₁_sym : (Matrix.toEuclideanLin (B₁ : Matrix (Fin N) (Fin N) ℝ)).IsSymmetric :=
    isSymmetric_toEuclideanLin_of_isHermitian hB₁.isHermitian
  let d : Module.End.Eigenvalues T → ℕ :=
    fun μ ↦ Module.finrank ℝ (Module.End.eigenspace T μ)
  let hA₁_res : ∀ μ : Module.End.Eigenvalues T,
      ((Matrix.toEuclideanLin (A₁ : Matrix (Fin N) (Fin N) ℝ)).restrict (hinv_A₁ μ)).IsSymmetric :=
    fun μ ↦ hA₁_sym.restrict_invariant (hinv_A₁ μ)
  let hB₁_res : ∀ μ : Module.End.Eigenvalues T,
      ((Matrix.toEuclideanLin (B₁ : Matrix (Fin N) (Fin N) ℝ)).restrict (hinv_B₁ μ)).IsSymmetric :=
    fun μ ↦ hB₁_sym.restrict_invariant (hinv_B₁ μ)
  let bA : ∀ μ : Module.End.Eigenvalues T,
      OrthonormalBasis (Fin (d μ)) ℝ (Module.End.eigenspace T μ) :=
    fun μ ↦ (hA₁_res μ).eigenvectorBasis rfl
  let bB : ∀ μ : Module.End.Eigenvalues T,
      OrthonormalBasis (Fin (d μ)) ℝ (Module.End.eigenspace T μ) :=
    fun μ ↦ (hB₁_res μ).eigenvectorBasis rfl
  let α : ∀ μ : Module.End.Eigenvalues T, Fin (d μ) → ℝ :=
    fun μ ↦ (hA₁_res μ).eigenvalues rfl
  let β : ∀ μ : Module.End.Eigenvalues T, Fin (d μ) → ℝ :=
    fun μ ↦ (hB₁_res μ).eigenvalues rfl
  have hμ_pos : ∀ μ : Module.End.Eigenvalues T, 0 < (μ : ℝ) := by
    intro μ
    obtain ⟨v, hv_mem, hv_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp μ.2)
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hv_ofLp : v.ofLp ≠ 0 := fun h0 ↦ hv_ne (by ext i; exact congr_fun h0 i)
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM_pos).2 hv_ofLp
    have hq : star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = ⟪T v, v⟫_ℝ := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    rw [hq, hv_mem, real_inner_smul_left, real_inner_self_eq_norm_sq] at hpos
    have hnsq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    exact pos_of_mul_pos_left hpos hnsq.le
  have hpos_eig : ∀ {P : Matrix (Fin N) (Fin N) ℝ}, P.PosDef →
      ∀ {u : EuclideanSpace ℝ (Fin N)} {c : ℝ},
      u ≠ 0 → Matrix.toEuclideanLin P u = c • u → 0 < c := by
    intro P hP u c hu hPu
    have hu_ofLp : u.ofLp ≠ 0 := fun h0 ↦ hu (by ext i; exact congr_fun h0 i)
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hu_ofLp
    have hq : star u.ofLp ⬝ᵥ (P *ᵥ u.ofLp) = ⟪Matrix.toEuclideanLin P u, u⟫_ℝ := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    rw [hq, hPu, real_inner_smul_left, real_inner_self_eq_norm_sq] at hpos
    exact pos_of_mul_pos_left hpos (sq_pos_of_pos (norm_pos_iff.mpr hu)).le
  have hα_eig : ∀ (μ : Module.End.Eigenvalues T) (j : Fin (d μ)),
      Matrix.toEuclideanLin (A₁ : Matrix (Fin N) (Fin N) ℝ)
        (bA μ j : EuclideanSpace ℝ (Fin N)) = α μ j • (bA μ j : EuclideanSpace ℝ (Fin N)) := by
    intro μ j
    exact congr_arg Subtype.val ((hA₁_res μ).apply_eigenvectorBasis rfl j)
  have hβ_eig : ∀ (μ : Module.End.Eigenvalues T) (j : Fin (d μ)),
      Matrix.toEuclideanLin (B₁ : Matrix (Fin N) (Fin N) ℝ)
        (bB μ j : EuclideanSpace ℝ (Fin N)) = β μ j • (bB μ j : EuclideanSpace ℝ (Fin N)) := by
    intro μ j
    exact congr_arg Subtype.val ((hB₁_res μ).apply_eigenvectorBasis rfl j)
  have hα_pos : ∀ (μ : Module.End.Eigenvalues T) (j : Fin (d μ)), 0 < α μ j := by
    intro μ j
    have hne : (bA μ j : EuclideanSpace ℝ (Fin N)) ≠ 0 :=
      Submodule.coe_eq_zero.not.mpr
        (norm_ne_zero_iff.mp (by rw [(bA μ).orthonormal.1 j]; exact one_ne_zero))
    exact hpos_eig hA₁ hne (hα_eig μ j)
  have hβ_pos : ∀ (μ : Module.End.Eigenvalues T) (j : Fin (d μ)), 0 < β μ j := by
    intro μ j
    have hne : (bB μ j : EuclideanSpace ℝ (Fin N)) ≠ 0 :=
      Submodule.coe_eq_zero.not.mpr
        (norm_ne_zero_iff.mp (by rw [(bB μ).orthonormal.1 j]; exact one_ne_zero))
    exact hpos_eig hB₁ hne (hβ_eig μ j)
  have hpartner_eig : ∀ {P Q : Matrix (Fin N) (Fin N) ℝ}, P.PosDef → P * Q = M →
      ∀ (μ : Module.End.Eigenvalues T) {u : EuclideanSpace ℝ (Fin N)} {c : ℝ},
      u ∈ Module.End.eigenspace T μ → 0 < c → Matrix.toEuclideanLin P u = c • u →
      Matrix.toEuclideanLin Q u = ((μ : ℝ) / c) • u := by
    intro P Q hP hPQ μ u c hu hc hPu
    have hMu : Matrix.toEuclideanLin M u = (μ : ℝ) • u := Module.End.mem_eigenspace_iff.mp hu
    have hPQu : Matrix.toEuclideanLin P (Matrix.toEuclideanLin Q u) = (μ : ℝ) • u := by
      rw [← toEuclideanLin_mul_apply, hPQ, hMu]
    have hP_diff : Matrix.toEuclideanLin P (Matrix.toEuclideanLin Q u - ((μ : ℝ) / c) • u) = 0 := by
      rw [map_sub, map_smul, hPQu, hPu, smul_smul, div_mul_cancel₀ _ hc.ne', sub_self]
    by_contra hne
    have hw_ne : Matrix.toEuclideanLin Q u - ((μ : ℝ) / c) • u ≠ 0 := sub_ne_zero.mpr hne
    have hw_lp : (Matrix.toEuclideanLin Q u - ((μ : ℝ) / c) • u).ofLp ≠ 0 :=
      fun h0 ↦ hw_ne (by ext i; exact congr_fun h0 i)
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hw_lp
    have hq : star (Matrix.toEuclideanLin Q u - ((μ : ℝ) / c) • u).ofLp ⬝ᵥ
        (P *ᵥ (Matrix.toEuclideanLin Q u - ((μ : ℝ) / c) • u).ofLp) =
        ⟪Matrix.toEuclideanLin P (Matrix.toEuclideanLin Q u - ((μ : ℝ) / c) • u),
          Matrix.toEuclideanLin Q u - ((μ : ℝ) / c) • u⟫_ℝ := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    rw [hq, hP_diff, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  have hA₂_eig : ∀ (μ : Module.End.Eigenvalues T) (j : Fin (d μ)),
      Matrix.toEuclideanLin (A₂ : Matrix (Fin N) (Fin N) ℝ)
        (bA μ j : EuclideanSpace ℝ (Fin N)) =
        ((μ : ℝ) / α μ j) • (bA μ j : EuclideanSpace ℝ (Fin N)) := fun μ j ↦
    hpartner_eig hA₁ rfl μ (bA μ j).2 (hα_pos μ j) (hα_eig μ j)
  have hB₂_eig : ∀ (μ : Module.End.Eigenvalues T) (j : Fin (d μ)),
      Matrix.toEuclideanLin (B₂ : Matrix (Fin N) (Fin N) ℝ)
        (bB μ j : EuclideanSpace ℝ (Fin N)) =
        ((μ : ℝ) / β μ j) • (bB μ j : EuclideanSpace ℝ (Fin N)) := fun μ j ↦
    hpartner_eig hB₁ hprod_eq.symm μ (bB μ j).2 (hβ_pos μ j) (hβ_eig μ j)
  have hcfc_trace : ∀ {P : Matrix (Fin N) (Fin N) ℝ} (hPH : P.IsHermitian)
      (b : ∀ μ : Module.End.Eigenvalues T,
        OrthonormalBasis (Fin (d μ)) ℝ (Module.End.eigenspace T μ))
      (γ : ∀ μ : Module.End.Eigenvalues T, Fin (d μ) → ℝ),
      (∀ (μ : Module.End.Eigenvalues T) (j : Fin (d μ)),
        Matrix.toEuclideanLin P (b μ j : EuclideanSpace ℝ (Fin N)) =
          γ μ j • (b μ j : EuclideanSpace ℝ (Fin N))) →
      (cfc f P).trace = ∑ μ : Module.End.Eigenvalues T, ∑ j : Fin (d μ), f (γ μ j) := by
    intro P hPH b γ heigP
    have hcfc_b : ∀ (μ : Module.End.Eigenvalues T) (j : Fin (d μ)),
        Matrix.toEuclideanLin (cfc f P) (b μ j : EuclideanSpace ℝ (Fin N)) =
          f (γ μ j) • (b μ j : EuclideanSpace ℝ (Fin N)) := fun μ j ↦
      hPH.toEuclideanLin_cfc_apply_of_apply_eq_smul f (heigP μ j)
    have hinv_cfc : ∀ (μ : Module.End.Eigenvalues T),
        ∀ v ∈ Module.End.eigenspace T μ,
        Matrix.toEuclideanLin (cfc f P) v ∈ Module.End.eigenspace T μ := by
      intro μ v hv
      let w : Module.End.eigenspace T μ := ⟨v, hv⟩
      have hw_sum : (w : EuclideanSpace ℝ (Fin N)) =
          ∑ j : Fin (d μ), ((b μ).repr w).ofLp j • (b μ j : EuclideanSpace ℝ (Fin N)) := by
        have h := ((b μ).sum_repr w).symm
        exact (congr_arg Subtype.val h).trans (by simp)
      change Matrix.toEuclideanLin (cfc f P) (w : EuclideanSpace ℝ (Fin N)) ∈ _
      rw [hw_sum, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [map_smul, hcfc_b μ j]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (b μ j).2)
    exact trace_eq_sum_eigenspaces_of_eigenbases hT hinv_cfc b (fun μ j ↦ f (γ μ j)) fun μ j ↦
      Subtype.ext (hcfc_b μ j)
  rw [traceFun_apply, traceFun_apply, traceFun_apply, traceFun_apply,
    hcfc_trace hA₁.isHermitian bA α hα_eig,
    hcfc_trace hA₂.isHermitian bA (fun μ j ↦ (μ : ℝ) / α μ j) hA₂_eig,
    hcfc_trace hB₁.isHermitian bB β hβ_eig,
    hcfc_trace hB₂.isHermitian bB (fun μ j ↦ (μ : ℝ) / β μ j) hB₂_eig,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hα_le_β : α μ j ≤ β μ j := by
    refine (hA₁_res μ).eigenvalue_mono (hB₁_res μ) rfl (fun w ↦ ?_) j
    simp only [RCLike.re_to_real]
    change ⟪Matrix.toEuclideanLin (A₁ : Matrix (Fin N) (Fin N) ℝ) w, (w : EuclideanSpace ℝ _)⟫_ℝ ≤
      ⟪Matrix.toEuclideanLin (B₁ : Matrix (Fin N) (Fin N) ℝ) w, (w : EuclideanSpace ℝ _)⟫_ℝ
    exact (selfAdjoint_le_iff_inner_toEuclideanLin.mp hA₁B₁) w
  have hdiv_le_α : (μ : ℝ) / α μ j ≤ α μ j := by
    have hle := (selfAdjoint_le_iff_inner_toEuclideanLin.mp hA₂A₁)
      (bA μ j : EuclideanSpace ℝ (Fin N))
    rw [hA₂_eig μ j, hα_eig μ j, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, Submodule.norm_coe, (bA μ).orthonormal.1 j, one_pow,
      mul_one, mul_one] at hle
    exact hle
  have hdiv_β_le_α : (μ : ℝ) / β μ j ≤ α μ j :=
    (div_le_div_of_nonneg_left (hμ_pos μ).le (hα_pos μ j) hα_le_β).trans hdiv_le_α
  have hμ := hμ_pos μ
  have hαj := hα_pos μ j
  have hβj := hβ_pos μ j
  let s₁ : ℝ := Real.log (α μ j)
  let s₂ : ℝ := Real.log ((μ : ℝ) / α μ j)
  let t₁ : ℝ := Real.log (β μ j)
  let t₂ : ℝ := Real.log ((μ : ℝ) / β μ j)
  have ht₂s₁ : t₂ ≤ s₁ := Real.log_le_log (div_pos hμ hβj) hdiv_β_le_α
  have hs₁t₁ : s₁ ≤ t₁ := Real.log_le_log hαj hα_le_β
  have hsum_log : s₁ + s₂ = t₁ + t₂ := by
    simp only [s₁, s₂, t₁, t₂, Real.log_div hμ.ne' hαj.ne', Real.log_div hμ.ne' hβj.ne']
    ring
  have hconv_step := convex_two_point_sum_le hf_conv ht₂s₁ hs₁t₁ hsum_log
  simpa only [s₁, s₂, t₁, t₂, Real.exp_log hαj, Real.exp_log (div_pos hμ hαj),
    Real.exp_log hβj, Real.exp_log (div_pos hμ hβj)] using hconv_step

/-- Separating example showing that convexity of `t ↦ f (Real.exp t)` on `ℝ` does not require
monotonicity of `f` on `(0, ∞)`: `t ↦ (Real.exp t)⁻¹` is convex on `ℝ`, whereas `t ↦ t⁻¹` is not
monotone on `Set.Ioi 0`. -/
theorem convexOn_inv_comp_exp_not_monotoneOn :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ (Real.exp t)⁻¹) ∧
      ¬ MonotoneOn (fun t : ℝ ↦ t⁻¹) (Set.Ioi 0) := by
  refine ⟨?_, fun hmono ↦ ?_⟩
  · have heq : (fun t : ℝ ↦ (Real.exp t)⁻¹) = fun t : ℝ ↦ Real.exp (-t) :=
      funext fun t ↦ (Real.exp_neg t).symm
    rw [heq]
    have hlin : IsLinearMap ℝ (fun t : ℝ ↦ -t) :=
      ⟨fun x y ↦ neg_add x y, fun c x ↦ (smul_neg c x).symm⟩
    exact convexOn_exp.comp_linearMap hlin.mk'
  · have hle := hmono (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
    norm_num at hle

/-- Existence of non-commuting `2 × 2` positive definite real symmetric pairs satisfying the
multiplicative parallelogram hypotheses: there exist positive definite
`A₁, A₂, B₁, B₂ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ)` with `B₂ ≤ A₂ ≤ A₁ ≤ B₁`,
`Commute A₁ A₂`, `Commute B₁ B₂`, and `CFC.sqrt (A₁ * A₂) = CFC.sqrt (B₁ * B₂)` in
`Matrix (Fin 2) (Fin 2) ℝ`, while `A₁ * B₁ ≠ B₁ * A₁` (so the pairs do not jointly
diagonalize). -/
theorem exists_noncommuting_posDef_multiplicative_parallelogram_witness :
    ∃ A₁ A₂ B₁ B₂ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ),
      (A₁ : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
        (A₂ : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
        (B₁ : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
        (B₂ : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
        B₂ ≤ A₂ ∧ A₂ ≤ A₁ ∧ A₁ ≤ B₁ ∧
        Commute (A₁ : Matrix (Fin 2) (Fin 2) ℝ) (A₂ : Matrix (Fin 2) (Fin 2) ℝ) ∧
        Commute (B₁ : Matrix (Fin 2) (Fin 2) ℝ) (B₂ : Matrix (Fin 2) (Fin 2) ℝ) ∧
        CFC.sqrt ((A₁ : Matrix (Fin 2) (Fin 2) ℝ) * (A₂ : Matrix (Fin 2) (Fin 2) ℝ)) =
          CFC.sqrt ((B₁ : Matrix (Fin 2) (Fin 2) ℝ) * (B₂ : Matrix (Fin 2) (Fin 2) ℝ)) ∧
        (A₁ : Matrix (Fin 2) (Fin 2) ℝ) * (B₁ : Matrix (Fin 2) (Fin 2) ℝ) ≠
          (B₁ : Matrix (Fin 2) (Fin 2) ℝ) * (A₁ : Matrix (Fin 2) (Fin 2) ℝ) := by
  let A₁m : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 3]]
  let B₁m : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![1, 4]]
  have hA₁_sa : IsSelfAdjoint A₁m := by
    rw [← Matrix.isHermitian_iff_isSelfAdjoint]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₁m]
  have hB₁_sa : IsSelfAdjoint B₁m := by
    rw [← Matrix.isHermitian_iff_isSelfAdjoint]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₁m]
  let I₂ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := ⟨1, IsSelfAdjoint.one _⟩
  let A₁ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := ⟨A₁m, hA₁_sa⟩
  let B₁ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := ⟨B₁m, hB₁_sa⟩
  have hI_pos : (I₂ : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hI_le_A₁ : I₂ ≤ A₁ := by
    rw [selfAdjoint_le_iff_dotProduct_mulVec]
    intro v
    simp [I₂, A₁, A₁m, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hA₁_le_B₁ : A₁ ≤ B₁ := by
    rw [selfAdjoint_le_iff_dotProduct_mulVec]
    intro v
    simp [A₁, B₁, A₁m, B₁m, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 1)]
  have hA₁_pos : A₁m.PosDef := posDef_of_le hI_pos hI_le_A₁
  have hB₁_pos : B₁m.PosDef := posDef_of_le hA₁_pos hA₁_le_B₁
  let A₂ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨A₁m⁻¹, Matrix.isHermitian_iff_isSelfAdjoint.mp hA₁_pos.inv.isHermitian⟩
  let B₂ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨B₁m⁻¹, Matrix.isHermitian_iff_isSelfAdjoint.mp hB₁_pos.inv.isHermitian⟩
  have hA₂_le_I : A₂ ≤ I₂ := by
    have h := (posDef_inv_le_inv hI_pos hI_le_A₁).2
    have hone_inv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (one_mul 1)
    rw [selfAdjoint_le_iff_posSemidef]
    change ((1 : Matrix (Fin 2) (Fin 2) ℝ) - A₁m⁻¹).PosSemidef
    have hpsd : ((I₂ : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ - A₁m⁻¹).PosSemidef := Matrix.le_iff.mp h
    simpa only [I₂, hone_inv] using hpsd
  have hB₂_le_A₂ : B₂ ≤ A₂ := (posDef_inv_le_inv hA₁_pos hA₁_le_B₁).2
  have hmul_A : A₁m * A₁m⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A₁m (isUnit_iff_ne_zero.mpr hA₁_pos.det_pos.ne')
  have hinv_A : A₁m⁻¹ * A₁m = 1 :=
    Matrix.nonsing_inv_mul A₁m (isUnit_iff_ne_zero.mpr hA₁_pos.det_pos.ne')
  have hmul_B : B₁m * B₁m⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B₁m (isUnit_iff_ne_zero.mpr hB₁_pos.det_pos.ne')
  have hinv_B : B₁m⁻¹ * B₁m = 1 :=
    Matrix.nonsing_inv_mul B₁m (isUnit_iff_ne_zero.mpr hB₁_pos.det_pos.ne')
  have hncomm : A₁m * B₁m ≠ B₁m * A₁m := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [A₁m, B₁m, Matrix.mul_apply, Fin.sum_univ_two] at h01
  refine ⟨A₁, A₂, B₁, B₂, hA₁_pos, hA₁_pos.inv, hB₁_pos, hB₁_pos.inv,
    hB₂_le_A₂, hA₂_le_I.trans hI_le_A₁, hA₁_le_B₁,
    hmul_A.trans hinv_A.symm, hmul_B.trans hinv_B.symm, ?_, hncomm⟩
  change CFC.sqrt (A₁m * A₁m⁻¹) = CFC.sqrt (B₁m * B₁m⁻¹)
  rw [hmul_A, hmul_B]

end MultiplicativeParallelogram

end Papers.arxiv_2104_11605

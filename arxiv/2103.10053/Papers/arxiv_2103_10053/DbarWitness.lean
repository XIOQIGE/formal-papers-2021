module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Deng, Zhenyun Qin, "Soliton resolution
   for the Harry Dym equation with weighted Sobolev initial data", arXiv:2103.10053 (v1),
   https://arxiv.org/abs/2103.10053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10053.ConjugationDefs
public import Papers.arxiv_2103_10053.DbarDecomposition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Joint Non-Vacuity Witness for `Proposition 6.1`

This module instantiates `prop6_1_pointwise_decay`, `prop6_1_sigma7_exp_decay`,
`prop6_1_uniform_exp_decay`, and `jumpJ2Sigma7_literal_unbounded` simultaneously on
`reflectionExample` with $\lambda_0 = 1$, $t = 1$, $\varepsilon = 1/2$, and $M = 1$
(`nonvacuity_prop6_1_repaired`).
-/

public section

namespace Papers.arxiv_2103_10053

open Complex Matrix Set

private lemma norm_gt_half_of_normSq {z : ℂ} (hz : Complex.normSq z = 1 / 2) :
    (1 / 2 : ℝ) < ‖z‖ := by
  have hsq : ‖z‖ ^ 2 = 1 / 2 := by rw [← Complex.normSq_eq_norm_sq, hz]
  nlinarith [norm_nonneg z]

/-- Concrete joint non-vacuity witness (`reflectionExample`, `lam0 = 1`, `t = 1`, `ε = 1 / 2`,
`M = 1`) satisfying all hypotheses of `prop6_1_pointwise_decay`, `prop6_1_sigma7_exp_decay`,
`prop6_1_uniform_exp_decay`, and `jumpJ2Sigma7_literal_unbounded`, together with $r(-1) \ne 0$ and
non-emptiness of each outer contour subset $\Sigma_{k+1} \setminus U_{\pm\lambda_0}$. -/
theorem nonvacuity_prop6_1_repaired :
    ∃ (r : ℝ → ℂ) (R1 R3 R4 R6 R7 R8 : ℂ → ℂ) (lam0 t ε M : ℝ),
      IsAdmissibleReflection r lam0 ∧ 0 < t ∧ 0 < ε ∧ ε ≤ lam0 / 2 ∧ 0 < M ∧
      r (-lam0) ≠ 0 ∧ R1 ≠ 0 ∧ R3 ≠ 0 ∧ R4 ≠ 0 ∧ R6 ≠ 0 ∧ R7 ≠ 0 ∧ R8 ≠ 0 ∧
      (∀ lam : ℂ, ‖R1 lam‖ ≤ M ∧ ‖R3 lam‖ ≤ M ∧ ‖R4 lam‖ ≤ M ∧
        ‖R6 lam‖ ≤ M ∧ ‖R7 lam‖ ≤ M ∧ ‖R8 lam‖ ≤ M) ∧
      (∀ (k : Fin 8) (lam : ℂ), lam ∈ sigmaContour k lam0 →
        ∀ i j : Fin 2,
          ‖(jumpJ2Repaired R1 R3 R4 R6 R7 R8 k lam0 t lam - 1) i j‖ ≤
            M * Real.exp (-16 * t * |(|lam.re| - lam0)| * |lam.im| * (2 * lam0 + |lam.re|))) ∧
      (∀ lam : ℂ, lam ∈ sigmaContour 6 lam0 → ε < ‖lam + (lam0 : ℂ)‖ →
        ∀ i j : Fin 2,
          ‖(jumpJ2Sigma7Repaired R4 lam0 t lam - 1) i j‖ ≤
            M * Real.exp (-16 * t * (|lam.re| - lam0) * |lam.im| * (2 * lam0 + |lam.re|)) ∧
          ‖(jumpJ2Sigma7Repaired R4 lam0 t lam - 1) i j‖ ≤
            M * Real.exp (-16 * t * ε ^ 2 * lam0)) ∧
      (∀ (k : Fin 8) (lam : ℂ), lam ∈ sigmaContour k lam0 →
        (if k.val < 4 then ε < ‖lam - (lam0 : ℂ)‖ else ε < ‖lam + (lam0 : ℂ)‖) →
        ∀ i j : Fin 2,
          ‖(jumpJ2Repaired R1 R3 R4 R6 R7 R8 k lam0 t lam - 1) i j‖ ≤
            M * Real.exp (-16 * t * ε ^ 2 * lam0)) ∧
      (∀ k : Fin 8, ∃ lam ∈ sigmaContour k lam0,
        if k.val < 4 then ε < ‖lam - (lam0 : ℂ)‖ else ε < ‖lam + (lam0 : ℂ)‖) := by
  have hadm := nonvacuity_prop4_1_hypotheses
  have hr_neg1_ne : reflectionExample (-1) ≠ 0 := reflectionExample_neg_one_ne_zero
  let Rconst : ℂ → ℂ := fun _ ↦ starRingEnd ℂ (reflectionExample (-1))
  have hR_ne : Rconst ≠ 0 := fun h ↦ hr_neg1_ne <| by
    have h0 : Rconst 0 = 0 := congrFun h 0
    simpa [Rconst] using h0
  have hR_le : ∀ lam : ℂ, ‖Rconst lam‖ ≤ (1 : ℝ) := fun _ ↦ by
    have hlt1 := hadm.norm_lt_one (-1)
    simpa [Rconst, Complex.norm_conj] using hlt1.le
  refine ⟨reflectionExample, Rconst, Rconst, Rconst, Rconst, Rconst, Rconst,
    1, 1, 1 / 2, 1, hadm, one_pos, by norm_num, by norm_num, one_pos, hr_neg1_ne,
    hR_ne, hR_ne, hR_ne, hR_ne, hR_ne, hR_ne,
    fun lam ↦ ⟨hR_le lam, hR_le lam, hR_le lam, hR_le lam, hR_le lam, hR_le lam⟩,
    fun k lam hlam i j ↦ prop6_1_pointwise_decay one_pos one_pos hlam zero_le_one
      (hR_le lam) (hR_le lam) (hR_le lam) (hR_le lam) (hR_le lam) (hR_le lam) i j,
    fun lam hlam hout i j ↦ prop6_1_sigma7_exp_decay one_pos one_pos (by norm_num)
      hlam hout zero_le_one (hR_le lam) i j,
    fun k lam hlam hout i j ↦ prop6_1_uniform_exp_decay one_pos one_pos (by norm_num)
      hlam hout zero_le_one
      (hR_le lam) (hR_le lam) (hR_le lam) (hR_le lam) (hR_le lam) (hR_le lam) i j,
    fun k ↦ ?_⟩
  fin_cases k
  · refine ⟨(3 / 2 : ℝ) + (1 / 2 : ℝ) * I, ?_, ?_⟩
    · rw [mem_sigmaContour_iff one_pos]
      exact ⟨1 / 2, by norm_num, by simp; norm_num, by simp⟩
    · rw [ite_eq_left (by decide)]
      exact norm_gt_half_of_normSq (by rw [Complex.normSq_apply]; simp; norm_num)
  · refine ⟨(1 / 2 : ℝ) + (1 / 2 : ℝ) * I, ?_, ?_⟩
    · rw [mem_sigmaContour_iff one_pos]
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp; norm_num, by simp⟩
    · rw [ite_eq_left (by decide)]
      exact norm_gt_half_of_normSq (by rw [Complex.normSq_apply]; simp; norm_num)
  · refine ⟨(1 / 2 : ℝ) + (-(1 / 2 : ℝ)) * I, ?_, ?_⟩
    · rw [mem_sigmaContour_iff one_pos]
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp; norm_num, by simp⟩
    · rw [ite_eq_left (by decide)]
      exact norm_gt_half_of_normSq (by rw [Complex.normSq_apply]; simp; norm_num)
  · refine ⟨(3 / 2 : ℝ) + (-(1 / 2 : ℝ)) * I, ?_, ?_⟩
    · rw [mem_sigmaContour_iff one_pos]
      exact ⟨1 / 2, by norm_num, by simp; norm_num, by simp⟩
    · rw [ite_eq_left (by decide)]
      exact norm_gt_half_of_normSq (by rw [Complex.normSq_apply]; simp; norm_num)
  · refine ⟨(-(1 / 2 : ℝ) : ℝ) + (1 / 2 : ℝ) * I, ?_, ?_⟩
    · rw [mem_sigmaContour_iff one_pos]
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp; norm_num, by simp⟩
    · rw [ite_eq_right (by decide)]
      exact norm_gt_half_of_normSq (by rw [Complex.normSq_apply]; simp; norm_num)
  · refine ⟨(-(3 / 2 : ℝ) : ℝ) + (1 / 2 : ℝ) * I, ?_, ?_⟩
    · rw [mem_sigmaContour_iff one_pos]
      exact ⟨1 / 2, by norm_num, by simp; norm_num, by simp⟩
    · rw [ite_eq_right (by decide)]
      exact norm_gt_half_of_normSq (by rw [Complex.normSq_apply]; simp; norm_num)
  · refine ⟨sigma7Point 1 (1 / 2), sigma7Point_mem_sigmaContour one_pos (by norm_num), ?_⟩
    · rw [ite_eq_right (by decide)]
      exact norm_gt_half_of_normSq (by rw [Complex.normSq_apply]; simp; norm_num)
  · refine ⟨(-(1 / 2 : ℝ) : ℝ) + (-(1 / 2 : ℝ)) * I, ?_, ?_⟩
    · rw [mem_sigmaContour_iff one_pos]
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp; norm_num, by simp⟩
    · rw [ite_eq_right (by decide)]
      exact norm_gt_half_of_normSq (by rw [Complex.normSq_apply]; simp; norm_num)

end Papers.arxiv_2103_10053

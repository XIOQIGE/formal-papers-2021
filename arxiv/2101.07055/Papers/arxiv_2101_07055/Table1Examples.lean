module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Jia-hui Lv, Hang Xiao,
   "Explicit continuation methods with L-BFGS updating formulas for linearly constrained
   optimization problems", arXiv:2101.07055, https://arxiv.org/abs/2101.07055. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07055.Examples

/-!
# Table 1 Large-Scale Specializations and Nonconvex Witness (`arXiv:2101.07055v1`)

This module specializes the parameterized Appendix A convergence theorems in `Examples` to the
Table 1 large-scale dimensions (`n = 5000` and `n = 4800`) and provides the joint nonconvex
intended-domain witness for Benchmark Problem 8 from Xin-long Luo, Jia-hui Lv, and Hang Xiao,
*"Explicit continuation methods with L-BFGS updating formulas for linearly constrained optimization
problems"* (`arXiv:2101.07055v1`).

## Main declarations

- **Table 1 large-scale specializations (`n = 5000` and `n = 4800`) and nonconvex witness**:
  `Papers.arxiv_2101_07055.example1_table1_convergence`--
  `Papers.arxiv_2101_07055.example7_table1_convergence`,
  `Papers.arxiv_2101_07055.example8_table1_nonconvex_joint_witness`,
  `Papers.arxiv_2101_07055.example9_table1_convergence`,
  `Papers.arxiv_2101_07055.example10_table1_convergence`.

## Source correspondence

Anchored to `ptctrlbfgs.tex` (`arXiv:2101.07055v1`):

- Section 4 Table 1 (`\label{TABCOM}`, lines 1088--1120) and Appendix A Examples 1--10
  (lines 1195--1310): Table 1 specializations (`n = 5000` and `n = 4800`) and
  `Papers.arxiv_2101_07055.example8_table1_nonconvex_joint_witness`. (Table 1 prints `m = n/2` in
  the Example 2 row at line 1101, whereas Appendix A line 1208 defines `m = n/3`; here Example 2
  uses Appendix A's `n = 6 * d, m = 2 * d` instantiated at `d = 800`, giving `n = 4800,
  m = 1600`.)
-/

@[expose] public section

open Filter Matrix Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2101_07055

/-! ### Table 1 Large-Scale Specializations (`n = 5000` and `n = 4800`) -/

section Table1LargeScale

/-- Table 1 large-scale specialization of Benchmark Problem 1 (`d = 2500`, `n = 5000`, `m = 2500`):
exact dimension bounds, full row rank, unit projection norm, feasible initialization, exact global
constrained minimum `400000 / 11`, positive time-step lower bound, global projected-gradient
convergence, and finite-step `10⁻⁶` termination. -/
theorem example1_table1_convergence :
    Fintype.card (Fin 2500) = 2500 ∧ Fintype.card (Fin (2 * 2500)) = 5000 ∧
      (example1Mat 2500).rank = Fintype.card (Fin 2500) ∧ ‖projMatrix (example1Mat 2500)‖ = 1 ∧
      example1Init 2500 ∈ linearFeasibleSet (example1Mat 2500) (example1Rhs 2500) ∧
      feasibleInit (example1Mat 2500) (example1Rhs 2500) (example1Init 2500) =
        example1Init 2500 ∧
      IsLeast (example1Obj 2500 '' linearFeasibleSet (example1Mat 2500) (example1Rhs 2500))
        (400000 / 11) ∧
      (∃ δ > 0, ∀ k ≥ 1,
        EptctrParams.default.γ₂ * δ ≤
          (eptctrIter (example1Obj 2500) (example1Mat 2500) (example1Rhs 2500)
            EptctrParams.default (example1Init 2500) k).dt) ∧
      (Filter.liminf (fun k ↦ ‖(projMatrix (example1Mat 2500)).toEuclideanLin
        (gradient (example1Obj 2500)
          (eptctrSeq (example1Obj 2500) (example1Mat 2500) (example1Rhs 2500)
            EptctrParams.default (example1Init 2500) k))‖) Filter.atTop = 0) ∧
      (∃ k : ℕ,
        let xk := eptctrSeq (example1Obj 2500) (example1Mat 2500) (example1Rhs 2500)
          EptctrParams.default (example1Init 2500) k
        let lamk := kktMultiplier (example1Obj 2500) (example1Mat 2500) xk
        ‖(projMatrix (example1Mat 2500)).toEuclideanLin (gradient (example1Obj 2500) xk)‖ ≤
          (1 : ℝ) / 10 ^ 6 ∧
          ‖(gradient (fun z ↦ linearLagrangianFn (example1Obj 2500) (example1Mat 2500)
            (example1Rhs 2500) z lamk) xk).ofLp‖ ≤ (1 : ℝ) / 10 ^ 6 ∧
          ‖((example1Mat 2500).toEuclideanLin xk - example1Rhs 2500).ofLp‖ = 0 ∧
          ‖((example1Mat 2500).toEuclideanLin xk - example1Rhs 2500).ofLp‖ ≤
            (1 : ℝ) / 10 ^ 6) := by
  obtain ⟨hrank, hnorm, hdt, hlim, htol⟩ := table1_spec_of_sublevel_bounded (example1Init 2500)
    (example1Mat_rank 2500) (by simp only [Fintype.card_fin]; omega)
    ((contDiff_example1Obj 2500).of_le le_top) (bddBelow_range_example1Obj 2500)
    (isBounded_sublevel_example1 2500)
  exact ⟨Fintype.card_fin 2500, by rw [Fintype.card_fin], hrank, hnorm,
    example1Init_mem_linearFeasibleSet 2500, example1_feasibleInit_eq 2500,
    example1_isLeast_feasible_table1, hdt, hlim, htol⟩

/-- Table 1 large-scale specialization of Benchmark Problem 2 (`d = 800`, `n = 4800`, `m = 1600`):
infeasible starting point, feasible projection `feasibleInit`, unit projection norm, positive
time-step lower bound, global convergence, and `10⁻⁶` termination. -/
theorem example2_table1_convergence :
    Fintype.card (Fin (2 * 800)) = 1600 ∧ Fintype.card (Fin (6 * 800)) = 4800 ∧
      (example2Mat 800).rank = Fintype.card (Fin (2 * 800)) ∧ ‖projMatrix (example2Mat 800)‖ = 1 ∧
      example2Init 800 ∉ linearFeasibleSet (example2Mat 800) (example2Rhs 800) ∧
      feasibleInit (example2Mat 800) (example2Rhs 800) (example2Init 800) ∈
        linearFeasibleSet (example2Mat 800) (example2Rhs 800) ∧
      (∃ δ > 0, ∀ k ≥ 1,
        EptctrParams.default.γ₂ * δ ≤
          (eptctrIter (example2Obj 800) (example2Mat 800) (example2Rhs 800)
            EptctrParams.default (example2Init 800) k).dt) ∧
      (Filter.liminf (fun k ↦ ‖(projMatrix (example2Mat 800)).toEuclideanLin
        (gradient (example2Obj 800)
          (eptctrSeq (example2Obj 800) (example2Mat 800) (example2Rhs 800)
            EptctrParams.default (example2Init 800) k))‖) Filter.atTop = 0) ∧
      (∃ k : ℕ,
        let xk := eptctrSeq (example2Obj 800) (example2Mat 800) (example2Rhs 800)
          EptctrParams.default (example2Init 800) k
        let lamk := kktMultiplier (example2Obj 800) (example2Mat 800) xk
        ‖(projMatrix (example2Mat 800)).toEuclideanLin (gradient (example2Obj 800) xk)‖ ≤
          (1 : ℝ) / 10 ^ 6 ∧
          ‖(gradient (fun z ↦ linearLagrangianFn (example2Obj 800) (example2Mat 800)
            (example2Rhs 800) z lamk) xk).ofLp‖ ≤ (1 : ℝ) / 10 ^ 6 ∧
          ‖((example2Mat 800).toEuclideanLin xk - example2Rhs 800).ofLp‖ = 0 ∧
          ‖((example2Mat 800).toEuclideanLin xk - example2Rhs 800).ofLp‖ ≤
            (1 : ℝ) / 10 ^ 6) := by
  obtain ⟨hrank, hnorm, hdt, hlim, htol⟩ := table1_spec_of_sublevel_bounded (example2Init 800)
    (example2Mat_rank 800) (by simp only [Fintype.card_fin]; omega)
    ((contDiff_example2Obj 800).of_le le_top) (bddBelow_range_example2Obj 800)
    (isBounded_sublevel_example2 800)
  exact ⟨by rw [Fintype.card_fin], by rw [Fintype.card_fin],
    hrank, hnorm, example2Init_not_mem_linearFeasibleSet (by omega),
    feasibleInit_example2Init_mem_linearFeasibleSet 800, hdt, hlim, htol⟩

/-- Table 1 large-scale specialization of Benchmark Problem 3 (`d = 1600`, `n = 4800`, `m = 3200`):
infeasible starting point, feasible projection `feasibleInit`, unit projection norm, positive
time-step lower bound, global convergence, and `10⁻⁶` termination. -/
theorem example3_table1_convergence :
    Fintype.card (Fin (2 * 1600)) = 3200 ∧ Fintype.card (Fin (3 * 1600)) = 4800 ∧
      (example3Mat 1600).rank = Fintype.card (Fin (2 * 1600)) ∧
      ‖projMatrix (example3Mat 1600)‖ = 1 ∧
      example3Init 1600 ∉ linearFeasibleSet (example3Mat 1600) (example3Rhs 1600) ∧
      feasibleInit (example3Mat 1600) (example3Rhs 1600) (example3Init 1600) ∈
        linearFeasibleSet (example3Mat 1600) (example3Rhs 1600) ∧
      (∃ δ > 0, ∀ k ≥ 1,
        EptctrParams.default.γ₂ * δ ≤
          (eptctrIter (example3Obj 1600) (example3Mat 1600) (example3Rhs 1600)
            EptctrParams.default (example3Init 1600) k).dt) ∧
      (Filter.liminf (fun k ↦ ‖(projMatrix (example3Mat 1600)).toEuclideanLin
        (gradient (example3Obj 1600)
          (eptctrSeq (example3Obj 1600) (example3Mat 1600) (example3Rhs 1600)
            EptctrParams.default (example3Init 1600) k))‖) Filter.atTop = 0) ∧
      (∃ k : ℕ,
        let xk := eptctrSeq (example3Obj 1600) (example3Mat 1600) (example3Rhs 1600)
          EptctrParams.default (example3Init 1600) k
        let lamk := kktMultiplier (example3Obj 1600) (example3Mat 1600) xk
        ‖(projMatrix (example3Mat 1600)).toEuclideanLin (gradient (example3Obj 1600) xk)‖ ≤
          (1 : ℝ) / 10 ^ 6 ∧
          ‖(gradient (fun z ↦ linearLagrangianFn (example3Obj 1600) (example3Mat 1600)
            (example3Rhs 1600) z lamk) xk).ofLp‖ ≤ (1 : ℝ) / 10 ^ 6 ∧
          ‖((example3Mat 1600).toEuclideanLin xk - example3Rhs 1600).ofLp‖ = 0 ∧
          ‖((example3Mat 1600).toEuclideanLin xk - example3Rhs 1600).ofLp‖ ≤
            (1 : ℝ) / 10 ^ 6) := by
  obtain ⟨hrank, hnorm, hdt, hlim, htol⟩ := table1_spec_of_sublevel_bounded (example3Init 1600)
    (example3Mat_rank 1600) (by simp only [Fintype.card_fin]; omega)
    ((contDiff_example3Obj 1600).of_le le_top) (bddBelow_range_example3Obj 1600)
    (isBounded_sublevel_example3 1600)
  exact ⟨by rw [Fintype.card_fin], by rw [Fintype.card_fin],
    hrank, hnorm, example3Init_not_mem_linearFeasibleSet (by omega),
    feasibleInit_example3Init_mem_linearFeasibleSet 1600, hdt, hlim, htol⟩

/-- Table 1 large-scale specialization of Benchmark Problem 4 (`d = 2500`, `n = 5000`, `m = 2500`):
infeasible starting point, feasible projection `feasibleInit`, unit projection norm, positive
time-step lower bound, global convergence, and `10⁻⁶` termination. -/
theorem example4_table1_convergence :
    Fintype.card (Fin 2500) = 2500 ∧ Fintype.card (Fin (2 * 2500)) = 5000 ∧
      (example4Mat 2500).rank = Fintype.card (Fin 2500) ∧ ‖projMatrix (example4Mat 2500)‖ = 1 ∧
      example4Init 2500 ∉ linearFeasibleSet (example4Mat 2500) (example4Rhs 2500) ∧
      feasibleInit (example4Mat 2500) (example4Rhs 2500) (example4Init 2500) ∈
        linearFeasibleSet (example4Mat 2500) (example4Rhs 2500) ∧
      (∃ δ > 0, ∀ k ≥ 1,
        EptctrParams.default.γ₂ * δ ≤
          (eptctrIter (example4Obj 2500) (example4Mat 2500) (example4Rhs 2500)
            EptctrParams.default (example4Init 2500) k).dt) ∧
      (Filter.liminf (fun k ↦ ‖(projMatrix (example4Mat 2500)).toEuclideanLin
        (gradient (example4Obj 2500)
          (eptctrSeq (example4Obj 2500) (example4Mat 2500) (example4Rhs 2500)
            EptctrParams.default (example4Init 2500) k))‖) Filter.atTop = 0) ∧
      (∃ k : ℕ,
        let xk := eptctrSeq (example4Obj 2500) (example4Mat 2500) (example4Rhs 2500)
          EptctrParams.default (example4Init 2500) k
        let lamk := kktMultiplier (example4Obj 2500) (example4Mat 2500) xk
        ‖(projMatrix (example4Mat 2500)).toEuclideanLin (gradient (example4Obj 2500) xk)‖ ≤
          (1 : ℝ) / 10 ^ 6 ∧
          ‖(gradient (fun z ↦ linearLagrangianFn (example4Obj 2500) (example4Mat 2500)
            (example4Rhs 2500) z lamk) xk).ofLp‖ ≤ (1 : ℝ) / 10 ^ 6 ∧
          ‖((example4Mat 2500).toEuclideanLin xk - example4Rhs 2500).ofLp‖ = 0 ∧
          ‖((example4Mat 2500).toEuclideanLin xk - example4Rhs 2500).ofLp‖ ≤
            (1 : ℝ) / 10 ^ 6) := by
  obtain ⟨hrank, hnorm, hdt, hlim, htol⟩ := table1_spec_of_sublevel_bounded (example4Init 2500)
    (example4Mat_rank 2500) (by simp only [Fintype.card_fin]; omega)
    ((contDiff_example4Obj 2500).of_le le_top) (bddBelow_range_example4Obj 2500)
    (isBounded_sublevel_example4 2500)
  exact ⟨Fintype.card_fin 2500, by rw [Fintype.card_fin], hrank, hnorm,
    example4Init_not_mem_linearFeasibleSet (by omega),
    feasibleInit_example4Init_mem_linearFeasibleSet 2500, hdt, hlim, htol⟩

/-- Table 1 large-scale specialization of Benchmark Problem 5 (`d = 2500`, `n = 5000`, `m = 2500`):
feasible starting point (`feasibleInit` equals `example5Init 2500`), unit projection norm,
positive time-step lower bound, global convergence, and `10⁻⁶` termination. -/
theorem example5_table1_convergence :
    Fintype.card (Fin 2500) = 2500 ∧ Fintype.card (Fin (2 * 2500)) = 5000 ∧
      (example5Mat 2500).rank = Fintype.card (Fin 2500) ∧ ‖projMatrix (example5Mat 2500)‖ = 1 ∧
      example5Init 2500 ∈ linearFeasibleSet (example5Mat 2500) (example5Rhs 2500) ∧
      feasibleInit (example5Mat 2500) (example5Rhs 2500) (example5Init 2500) =
        example5Init 2500 ∧
      (∃ δ > 0, ∀ k ≥ 1,
        EptctrParams.default.γ₂ * δ ≤
          (eptctrIter (example5Obj 2500) (example5Mat 2500) (example5Rhs 2500)
            EptctrParams.default (example5Init 2500) k).dt) ∧
      (Filter.liminf (fun k ↦ ‖(projMatrix (example5Mat 2500)).toEuclideanLin
        (gradient (example5Obj 2500)
          (eptctrSeq (example5Obj 2500) (example5Mat 2500) (example5Rhs 2500)
            EptctrParams.default (example5Init 2500) k))‖) Filter.atTop = 0) ∧
      (∃ k : ℕ,
        let xk := eptctrSeq (example5Obj 2500) (example5Mat 2500) (example5Rhs 2500)
          EptctrParams.default (example5Init 2500) k
        let lamk := kktMultiplier (example5Obj 2500) (example5Mat 2500) xk
        ‖(projMatrix (example5Mat 2500)).toEuclideanLin (gradient (example5Obj 2500) xk)‖ ≤
          (1 : ℝ) / 10 ^ 6 ∧
          ‖(gradient (fun z ↦ linearLagrangianFn (example5Obj 2500) (example5Mat 2500)
            (example5Rhs 2500) z lamk) xk).ofLp‖ ≤ (1 : ℝ) / 10 ^ 6 ∧
          ‖((example5Mat 2500).toEuclideanLin xk - example5Rhs 2500).ofLp‖ = 0 ∧
          ‖((example5Mat 2500).toEuclideanLin xk - example5Rhs 2500).ofLp‖ ≤
            (1 : ℝ) / 10 ^ 6) := by
  obtain ⟨hrank, hnorm, hdt, hlim, htol⟩ := table1_spec_of_sublevel_bounded (example5Init 2500)
    (example5Mat_rank 2500) (by simp only [Fintype.card_fin]; omega)
    ((contDiff_example5Obj 2500).of_le le_top) (bddBelow_range_example5Obj 2500)
    (isBounded_sublevel_example5 2500)
  exact ⟨Fintype.card_fin 2500, by rw [Fintype.card_fin], hrank, hnorm,
    example5Init_mem_linearFeasibleSet 2500, example5_feasibleInit_eq 2500, hdt, hlim, htol⟩

/-- Table 1 large-scale specialization of Benchmark Problem 6 (`d = 1600`, `n = 4800`, `m = 3200`):
infeasible starting point, feasible projection `feasibleInit`, unit projection norm, positive
time-step lower bound, global convergence, and `10⁻⁶` termination. -/
theorem example6_table1_convergence :
    Fintype.card (Fin (2 * 1600)) = 3200 ∧ Fintype.card (Fin (3 * 1600)) = 4800 ∧
      (example6Mat 1600).rank = Fintype.card (Fin (2 * 1600)) ∧
      ‖projMatrix (example6Mat 1600)‖ = 1 ∧
      example6Init 1600 ∉ linearFeasibleSet (example6Mat 1600) (example6Rhs 1600) ∧
      feasibleInit (example6Mat 1600) (example6Rhs 1600) (example6Init 1600) ∈
        linearFeasibleSet (example6Mat 1600) (example6Rhs 1600) ∧
      (∃ δ > 0, ∀ k ≥ 1,
        EptctrParams.default.γ₂ * δ ≤
          (eptctrIter (example6Obj 1600) (example6Mat 1600) (example6Rhs 1600)
            EptctrParams.default (example6Init 1600) k).dt) ∧
      (Filter.liminf (fun k ↦ ‖(projMatrix (example6Mat 1600)).toEuclideanLin
        (gradient (example6Obj 1600)
          (eptctrSeq (example6Obj 1600) (example6Mat 1600) (example6Rhs 1600)
            EptctrParams.default (example6Init 1600) k))‖) Filter.atTop = 0) ∧
      (∃ k : ℕ,
        let xk := eptctrSeq (example6Obj 1600) (example6Mat 1600) (example6Rhs 1600)
          EptctrParams.default (example6Init 1600) k
        let lamk := kktMultiplier (example6Obj 1600) (example6Mat 1600) xk
        ‖(projMatrix (example6Mat 1600)).toEuclideanLin (gradient (example6Obj 1600) xk)‖ ≤
          (1 : ℝ) / 10 ^ 6 ∧
          ‖(gradient (fun z ↦ linearLagrangianFn (example6Obj 1600) (example6Mat 1600)
            (example6Rhs 1600) z lamk) xk).ofLp‖ ≤ (1 : ℝ) / 10 ^ 6 ∧
          ‖((example6Mat 1600).toEuclideanLin xk - example6Rhs 1600).ofLp‖ = 0 ∧
          ‖((example6Mat 1600).toEuclideanLin xk - example6Rhs 1600).ofLp‖ ≤
            (1 : ℝ) / 10 ^ 6) := by
  obtain ⟨hrank, hnorm, hdt, hlim, htol⟩ := table1_spec_of_sublevel_bounded (example6Init 1600)
    (example6Mat_rank 1600) (by simp only [Fintype.card_fin]; omega)
    ((contDiff_example6Obj 1600).of_le le_top) (bddBelow_range_example6Obj 1600)
    (isBounded_sublevel_example6 1600)
  exact ⟨by rw [Fintype.card_fin], by rw [Fintype.card_fin],
    hrank, hnorm, example6Init_not_mem_linearFeasibleSet (by omega),
    feasibleInit_example6Init_mem_linearFeasibleSet 1600, hdt, hlim, htol⟩

/-- Table 1 large-scale specialization of Benchmark Problem 7 (`d = 2500`, `n = 5000`, `m = 2500`):
infeasible starting point, feasible projection `feasibleInit`, unit projection norm, positive
time-step lower bound, global convergence, and `10⁻⁶` termination. -/
theorem example7_table1_convergence :
    Fintype.card (Fin 2500) = 2500 ∧ Fintype.card (Fin (2 * 2500)) = 5000 ∧
      (example7Mat 2500).rank = Fintype.card (Fin 2500) ∧ ‖projMatrix (example7Mat 2500)‖ = 1 ∧
      example7Init 2500 ∉ linearFeasibleSet (example7Mat 2500) (example7Rhs 2500) ∧
      feasibleInit (example7Mat 2500) (example7Rhs 2500) (example7Init 2500) ∈
        linearFeasibleSet (example7Mat 2500) (example7Rhs 2500) ∧
      (∃ δ > 0, ∀ k ≥ 1,
        EptctrParams.default.γ₂ * δ ≤
          (eptctrIter (example7Obj 2500) (example7Mat 2500) (example7Rhs 2500)
            EptctrParams.default (example7Init 2500) k).dt) ∧
      (Filter.liminf (fun k ↦ ‖(projMatrix (example7Mat 2500)).toEuclideanLin
        (gradient (example7Obj 2500)
          (eptctrSeq (example7Obj 2500) (example7Mat 2500) (example7Rhs 2500)
            EptctrParams.default (example7Init 2500) k))‖) Filter.atTop = 0) ∧
      (∃ k : ℕ,
        let xk := eptctrSeq (example7Obj 2500) (example7Mat 2500) (example7Rhs 2500)
          EptctrParams.default (example7Init 2500) k
        let lamk := kktMultiplier (example7Obj 2500) (example7Mat 2500) xk
        ‖(projMatrix (example7Mat 2500)).toEuclideanLin (gradient (example7Obj 2500) xk)‖ ≤
          (1 : ℝ) / 10 ^ 6 ∧
          ‖(gradient (fun z ↦ linearLagrangianFn (example7Obj 2500) (example7Mat 2500)
            (example7Rhs 2500) z lamk) xk).ofLp‖ ≤ (1 : ℝ) / 10 ^ 6 ∧
          ‖((example7Mat 2500).toEuclideanLin xk - example7Rhs 2500).ofLp‖ = 0 ∧
          ‖((example7Mat 2500).toEuclideanLin xk - example7Rhs 2500).ofLp‖ ≤
            (1 : ℝ) / 10 ^ 6) := by
  obtain ⟨hrank, hnorm, hdt, hlim, htol⟩ := table1_spec_of_sublevel_bounded (example7Init 2500)
    (example7Mat_rank 2500) (by simp only [Fintype.card_fin]; omega)
    ((contDiff_example7Obj 2500).of_le le_top) (bddBelow_range_example7Obj 2500)
    (isBounded_sublevel_example7 2500)
  exact ⟨Fintype.card_fin 2500, by rw [Fintype.card_fin], hrank, hnorm,
    example7Init_not_mem_linearFeasibleSet (by omega),
    feasibleInit_example7Init_mem_linearFeasibleSet 2500, hdt, hlim, htol⟩

/-- Joint intended-domain witness on the large-scale nonconvex Benchmark Problem 8 (`d = 1600`,
`n = 4800`, `m = 1600`): simultaneously certifies full row rank, strict dimension inequality
`1600 < 4800`, unit projection matrix norm `‖P‖ = 1`, infeasibility of `example8Init 1600` and
feasibility of `feasibleInit`, genuine nonconvexity on `linearFeasibleSet`, `C¹` smoothness,
lower boundedness and gradient Lipschitz continuity on the constrained sublevel set, positive
time-step lower bound, `liminf ‖P ∇f(x_k)‖ = 0`, and `10⁻⁶` finite-step KKT/feasibility
termination. -/
theorem example8_table1_nonconvex_joint_witness :
    Fintype.card (Fin 1600) = 1600 ∧ Fintype.card (Fin (3 * 1600)) = 4800 ∧
      Fintype.card (Fin 1600) < Fintype.card (Fin 4800) ∧
      (example8Mat 1600).rank = Fintype.card (Fin 1600) ∧
      ‖projMatrix (example8Mat 1600)‖ = 1 ∧
      example8Init 1600 ∉ linearFeasibleSet (example8Mat 1600) (example8Rhs 1600) ∧
      feasibleInit (example8Mat 1600) (example8Rhs 1600) (example8Init 1600) ∈
        linearFeasibleSet (example8Mat 1600) (example8Rhs 1600) ∧
      ¬ ConvexOn ℝ (linearFeasibleSet (example8Mat 1600) (example8Rhs 1600)) (example8Obj 1600) ∧
      ContDiff ℝ 1 (example8Obj 1600) ∧
      BddBelow (example8Obj 1600 ''
        constrainedLevelSet (example8Obj 1600) (example8Mat 1600) (example8Rhs 1600)
          (feasibleInit (example8Mat 1600) (example8Rhs 1600) (example8Init 1600))) ∧
      (∃ Lc : ℝ, 0 ≤ Lc ∧
        ∀ x ∈ constrainedLevelSet (example8Obj 1600) (example8Mat 1600) (example8Rhs 1600)
          (feasibleInit (example8Mat 1600) (example8Rhs 1600) (example8Init 1600)),
        ∀ y ∈ constrainedLevelSet (example8Obj 1600) (example8Mat 1600) (example8Rhs 1600)
          (feasibleInit (example8Mat 1600) (example8Rhs 1600) (example8Init 1600)),
          ‖gradient (example8Obj 1600) x - gradient (example8Obj 1600) y‖ ≤ Lc * ‖x - y‖) ∧
      (∃ δ > 0, ∀ k ≥ 1,
        EptctrParams.default.γ₂ * δ ≤
          (eptctrIter (example8Obj 1600) (example8Mat 1600) (example8Rhs 1600)
            EptctrParams.default (example8Init 1600) k).dt) ∧
      (Filter.liminf (fun k ↦ ‖(projMatrix (example8Mat 1600)).toEuclideanLin
        (gradient (example8Obj 1600)
          (eptctrSeq (example8Obj 1600) (example8Mat 1600) (example8Rhs 1600)
            EptctrParams.default (example8Init 1600) k))‖) Filter.atTop = 0) ∧
      (∃ k : ℕ,
        let xk := eptctrSeq (example8Obj 1600) (example8Mat 1600) (example8Rhs 1600)
          EptctrParams.default (example8Init 1600) k
        let lamk := kktMultiplier (example8Obj 1600) (example8Mat 1600) xk
        ‖(projMatrix (example8Mat 1600)).toEuclideanLin (gradient (example8Obj 1600) xk)‖ ≤
          (1 : ℝ) / 10 ^ 6 ∧
          ‖(gradient (fun z ↦ linearLagrangianFn (example8Obj 1600) (example8Mat 1600)
            (example8Rhs 1600) z lamk) xk).ofLp‖ ≤ (1 : ℝ) / 10 ^ 6 ∧
          ‖((example8Mat 1600).toEuclideanLin xk - example8Rhs 1600).ofLp‖ = 0 ∧
          ‖((example8Mat 1600).toEuclideanLin xk - example8Rhs 1600).ofLp‖ ≤
            (1 : ℝ) / 10 ^ 6) := by
  have hrank := example8Mat_rank 1600
  have hcard : Fintype.card (Fin 1600) < Fintype.card (Fin (3 * 1600)) := by
    simp only [Fintype.card_fin]; omega
  have hcard4800 : Fintype.card (Fin 1600) < Fintype.card (Fin 4800) := by
    simp only [Fintype.card_fin]; omega
  have hf2 : ContDiff ℝ 2 (example8Obj 1600) := (contDiff_example8Obj 1600).of_le le_top
  have hf1 : ContDiff ℝ 1 (example8Obj 1600) := (contDiff_example8Obj 1600).of_le le_top
  have hbdd_S : BddBelow (example8Obj 1600 ''
      constrainedLevelSet (example8Obj 1600) (example8Mat 1600) (example8Rhs 1600)
        (feasibleInit (example8Mat 1600) (example8Rhs 1600) (example8Init 1600))) :=
    (bddBelow_range_example8Obj 1600).mono (Set.image_subset_range _ _)
  obtain ⟨hLip, hdt, hlim, _, _, htol⟩ :=
    eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example8Init 1600) hrank hf2
      (bddBelow_range_example8Obj 1600) (isBounded_sublevel_example8 1600)
  exact ⟨Fintype.card_fin 1600, by rw [Fintype.card_fin],
    hcard4800, hrank, l2_opNorm_projMatrix_eq_one hrank hcard,
    example8Init_not_mem_linearFeasibleSet (by omega),
    feasibleInit_example8Init_mem_linearFeasibleSet 1600,
    not_convexOn_example8Obj (by omega), hf1, hbdd_S, hLip, hdt, hlim, htol⟩

/-- Table 1 large-scale specialization of Benchmark Problem 9 (`d = 2500`, `n = 5000`, `m = 2500`):
feasible starting point (`feasibleInit` equals `example9Init 2500`), unit projection norm,
positive time-step lower bound, global convergence, and `10⁻⁶` termination. -/
theorem example9_table1_convergence :
    Fintype.card (Fin 2500) = 2500 ∧ Fintype.card (Fin (2 * 2500)) = 5000 ∧
      (example9Mat 2500).rank = Fintype.card (Fin 2500) ∧ ‖projMatrix (example9Mat 2500)‖ = 1 ∧
      example9Init 2500 ∈ linearFeasibleSet (example9Mat 2500) (example9Rhs 2500) ∧
      feasibleInit (example9Mat 2500) (example9Rhs 2500) (example9Init 2500) =
        example9Init 2500 ∧
      (∃ δ > 0, ∀ k ≥ 1,
        EptctrParams.default.γ₂ * δ ≤
          (eptctrIter (example9Obj 2500) (example9Mat 2500) (example9Rhs 2500)
            EptctrParams.default (example9Init 2500) k).dt) ∧
      (Filter.liminf (fun k ↦ ‖(projMatrix (example9Mat 2500)).toEuclideanLin
        (gradient (example9Obj 2500)
          (eptctrSeq (example9Obj 2500) (example9Mat 2500) (example9Rhs 2500)
            EptctrParams.default (example9Init 2500) k))‖) Filter.atTop = 0) ∧
      (∃ k : ℕ,
        let xk := eptctrSeq (example9Obj 2500) (example9Mat 2500) (example9Rhs 2500)
          EptctrParams.default (example9Init 2500) k
        let lamk := kktMultiplier (example9Obj 2500) (example9Mat 2500) xk
        ‖(projMatrix (example9Mat 2500)).toEuclideanLin (gradient (example9Obj 2500) xk)‖ ≤
          (1 : ℝ) / 10 ^ 6 ∧
          ‖(gradient (fun z ↦ linearLagrangianFn (example9Obj 2500) (example9Mat 2500)
            (example9Rhs 2500) z lamk) xk).ofLp‖ ≤ (1 : ℝ) / 10 ^ 6 ∧
          ‖((example9Mat 2500).toEuclideanLin xk - example9Rhs 2500).ofLp‖ = 0 ∧
          ‖((example9Mat 2500).toEuclideanLin xk - example9Rhs 2500).ofLp‖ ≤
            (1 : ℝ) / 10 ^ 6) := by
  obtain ⟨hrank, hnorm, hdt, hlim, htol⟩ := table1_spec_of_sublevel_bounded (example9Init 2500)
    (example9Mat_rank 2500) (by simp only [Fintype.card_fin]; omega)
    ((contDiff_example9Obj 2500).of_le le_top) (bddBelow_range_example9Obj 2500)
    (isBounded_sublevel_example9 2500)
  exact ⟨Fintype.card_fin 2500, by rw [Fintype.card_fin], hrank, hnorm,
    example9Init_mem_linearFeasibleSet 2500, example9_feasibleInit_eq 2500, hdt, hlim, htol⟩

/-- Table 1 large-scale specialization of Benchmark Problem 10 (`d = 1600`, `n = 4800`, `m = 1600`):
feasible starting point (`feasibleInit` equals `example10Init 1600`), unit projection norm,
positive time-step lower bound, global convergence, and `10⁻⁶` termination. -/
theorem example10_table1_convergence :
    Fintype.card (Fin 1600) = 1600 ∧ Fintype.card (Fin (3 * 1600)) = 4800 ∧
      (example10Mat 1600).rank = Fintype.card (Fin 1600) ∧
      ‖projMatrix (example10Mat 1600)‖ = 1 ∧
      example10Init 1600 ∈ linearFeasibleSet (example10Mat 1600) (example10Rhs 1600) ∧
      feasibleInit (example10Mat 1600) (example10Rhs 1600) (example10Init 1600) =
        example10Init 1600 ∧
      (∃ δ > 0, ∀ k ≥ 1,
        EptctrParams.default.γ₂ * δ ≤
          (eptctrIter (example10Obj 1600) (example10Mat 1600) (example10Rhs 1600)
            EptctrParams.default (example10Init 1600) k).dt) ∧
      (Filter.liminf (fun k ↦ ‖(projMatrix (example10Mat 1600)).toEuclideanLin
        (gradient (example10Obj 1600)
          (eptctrSeq (example10Obj 1600) (example10Mat 1600) (example10Rhs 1600)
            EptctrParams.default (example10Init 1600) k))‖) Filter.atTop = 0) ∧
      (∃ k : ℕ,
        let xk := eptctrSeq (example10Obj 1600) (example10Mat 1600) (example10Rhs 1600)
          EptctrParams.default (example10Init 1600) k
        let lamk := kktMultiplier (example10Obj 1600) (example10Mat 1600) xk
        ‖(projMatrix (example10Mat 1600)).toEuclideanLin (gradient (example10Obj 1600) xk)‖ ≤
          (1 : ℝ) / 10 ^ 6 ∧
          ‖(gradient (fun z ↦ linearLagrangianFn (example10Obj 1600) (example10Mat 1600)
            (example10Rhs 1600) z lamk) xk).ofLp‖ ≤ (1 : ℝ) / 10 ^ 6 ∧
          ‖((example10Mat 1600).toEuclideanLin xk - example10Rhs 1600).ofLp‖ = 0 ∧
          ‖((example10Mat 1600).toEuclideanLin xk - example10Rhs 1600).ofLp‖ ≤
            (1 : ℝ) / 10 ^ 6) := by
  obtain ⟨hrank, hnorm, hdt, hlim, htol⟩ := table1_spec_of_sublevel_bounded (example10Init 1600)
    (example10Mat_rank 1600) (by simp only [Fintype.card_fin]; omega)
    ((contDiff_example10Obj 1600).of_le le_top) (bddBelow_range_example10Obj 1600)
    (isBounded_sublevel_example10 1600)
  exact ⟨Fintype.card_fin 1600, by rw [Fintype.card_fin], hrank, hnorm,
    example10Init_mem_linearFeasibleSet 1600, example10_feasibleInit_eq 1600, hdt, hlim, htol⟩

end Table1LargeScale

end Papers.arxiv_2101_07055

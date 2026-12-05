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

public import Papers.arxiv_2101_07055.BenchmarksPart2
public import Papers.arxiv_2101_07055.Convergence

/-!
# Convergence Guarantees on General Coercive Problems and Appendix A Benchmarks

This module connects the smooth-coercive gradient-Lipschitzness infrastructure in `Benchmarks` and
`BenchmarksPart2` with the global convergence and finite-tolerance $\ell^\infty$ KKT stopping
guarantees in `Convergence` for Xin-long Luo, Jia-hui Lv, and Hang Xiao, *"Explicit continuation
methods with L-BFGS updating formulas for linearly constrained optimization problems"*
(`arXiv:2101.07055v1`).

## Main declarations

- **General smooth-coercive convergence bridge**:
  `Papers.arxiv_2101_07055.eptctr_convergence_of_contDiff_two_of_sublevel_bounded`,
  `Papers.arxiv_2101_07055.table1_spec_of_sublevel_bounded`.
- **Parameterized Appendix A benchmark convergence and termination (`d : ℕ`)**:
  `Papers.arxiv_2101_07055.example1_feasibleInit_eq`,
  `Papers.arxiv_2101_07055.example5_feasibleInit_eq`,
  `Papers.arxiv_2101_07055.example9_feasibleInit_eq`,
  `Papers.arxiv_2101_07055.example10_feasibleInit_eq`,
  `Papers.arxiv_2101_07055.example1_dt_lower_bound`--
  `Papers.arxiv_2101_07055.example10_dt_lower_bound`,
  `Papers.arxiv_2101_07055.example1_liminf_projGrad_eq_zero`--
  `Papers.arxiv_2101_07055.example10_liminf_projGrad_eq_zero`,
  `Papers.arxiv_2101_07055.example1_exists_step_linf_tol`--
  `Papers.arxiv_2101_07055.example10_exists_step_linf_tol`.

## Source correspondence

Anchored to `ptctrlbfgs.tex` (`arXiv:2101.07055v1`):

- Section 3 (`\eqref{LSCONFBD}`, `\eqref{DTGEPN}`, `\eqref{LIMPGKZ}`, lines 855--1028):
  `Papers.arxiv_2101_07055.eptctr_convergence_of_contDiff_two_of_sublevel_bounded`.
- Section 4 (`\eqref{FOOPTTOL}`--`\eqref{FEATOL}`, lines 1050--1058): $\ell^\infty$ KKT and
  feasibility termination at tolerance $10^{-6}$ in
  `Papers.arxiv_2101_07055.eptctr_convergence_of_contDiff_two_of_sublevel_bounded` and
  `Papers.arxiv_2101_07055.example1_exists_step_linf_tol`--
  `Papers.arxiv_2101_07055.example10_exists_step_linf_tol`.
- Appendix A Examples 1--10 (lines 1195--1310): parameterized convergence theorems
  (`example1_*`--`example10_*`). (Table 1 large-scale specializations are in `Table1Examples`.)
-/

@[expose] public section

open Filter Matrix Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2101_07055

/-! ### General Smooth-Coercive Convergence Bridge -/

section GeneralSmoothCoerciveBridge

private lemma lipschitz_constrainedLevelSet_of_sublevel_bounded
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (x₀ : EuclideanSpace ℝ n) (hf : ContDiff ℝ 2 f)
    (hsub : ∀ C : ℝ, Bornology.IsBounded {x | f x ≤ C ∧ x ∈ linearFeasibleSet A b}) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧
      ∀ x ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
      ∀ y ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
        ‖gradient f x - gradient f y‖ ≤ Lc * ‖x - y‖ := by
  have hS : Bornology.IsBounded (constrainedLevelSet f A b (feasibleInit A b x₀)) := by
    rw [constrainedLevelSet_def]
    exact hsub (f (feasibleInit A b x₀))
  exact exists_lipschitz_gradient_of_contDiff_two_of_isBounded hf hS

private lemma dt_lower_bound_of_sublevel_bounded
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (x₀ : EuclideanSpace ℝ n) (hA : A.rank = Fintype.card m) (hf : ContDiff ℝ 2 f)
    (hsub : ∀ C : ℝ, Bornology.IsBounded {x | f x ≤ C ∧ x ∈ linearFeasibleSet A b}) :
    ∃ δ > 0, ∀ k : ℕ,
      EptctrParams.default.γ₂ * δ ≤ (eptctrIter f A b EptctrParams.default x₀ k).dt := by
  obtain ⟨Lc, _, hLip⟩ := lipschitz_constrainedLevelSet_of_sublevel_bounded x₀ hf hsub
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  exact exists_eptctr_dt_lower_bound hA hf1 hLip

/-- Unified convergence and termination bridge for any `C²`, globally lower-bounded objective `f`
with bounded constrained sublevel sets under a full-row-rank linear equality constraint `A x = b`:
from these standing assumptions alone, deduces gradient Lipschitz continuity on the constrained
sublevel set `constrainedLevelSet f A b (feasibleInit A b x₀)`, a uniform positive time-step
lower bound for `EptctrParams.default`, `liminf ‖P ∇f(x_k)‖ = 0`, convergence along a strictly
increasing subsequence, and finite-step `ℓ^∞` KKT and feasibility termination for every `ε > 0`
(including `ε = 1 / 10 ^ 6`). -/
theorem eptctr_convergence_of_contDiff_two_of_sublevel_bounded
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (x₀ : EuclideanSpace ℝ n) (hA : A.rank = Fintype.card m) (hf : ContDiff ℝ 2 f)
    (hbdd : BddBelow (Set.range f))
    (hsub : ∀ C : ℝ, Bornology.IsBounded {x | f x ≤ C ∧ x ∈ linearFeasibleSet A b}) :
    (∃ Lc : ℝ, 0 ≤ Lc ∧
      ∀ x ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
      ∀ y ∈ constrainedLevelSet f A b (feasibleInit A b x₀),
        ‖gradient f x - gradient f y‖ ≤ Lc * ‖x - y‖) ∧
    (∃ δ > 0, ∀ k ≥ 1,
      EptctrParams.default.γ₂ * δ ≤ (eptctrIter f A b EptctrParams.default x₀ k).dt) ∧
    (Filter.liminf (fun k ↦ ‖(projMatrix A).toEuclideanLin
      (gradient f (eptctrSeq f A b EptctrParams.default x₀ k))‖) Filter.atTop = 0) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto
      (fun i ↦ ‖(projMatrix A).toEuclideanLin
        (gradient f (eptctrSeq f A b EptctrParams.default x₀ (φ i)))‖)
      Filter.atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      let xk := eptctrSeq f A b EptctrParams.default x₀ k
      let lamk := kktMultiplier f A xk
      ‖(projMatrix A).toEuclideanLin (gradient f xk)‖ ≤ ε ∧
        ‖(gradient (fun z ↦ linearLagrangianFn f A b z lamk) xk).ofLp‖ ≤ ε ∧
        ‖(A.toEuclideanLin xk - b).ofLp‖ = 0 ∧ ‖(A.toEuclideanLin xk - b).ofLp‖ ≤ ε) ∧
    (∃ k : ℕ,
      let xk := eptctrSeq f A b EptctrParams.default x₀ k
      let lamk := kktMultiplier f A xk
      ‖(projMatrix A).toEuclideanLin (gradient f xk)‖ ≤ (1 : ℝ) / 10 ^ 6 ∧
        ‖(gradient (fun z ↦ linearLagrangianFn f A b z lamk) xk).ofLp‖ ≤ (1 : ℝ) / 10 ^ 6 ∧
        ‖(A.toEuclideanLin xk - b).ofLp‖ = 0 ∧
        ‖(A.toEuclideanLin xk - b).ofLp‖ ≤ (1 : ℝ) / 10 ^ 6) := by
  obtain ⟨Lc, hLc, hLip⟩ := lipschitz_constrainedLevelSet_of_sublevel_bounded x₀ hf hsub
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hbdd_S : BddBelow (f '' constrainedLevelSet f A b (feasibleInit A b x₀)) :=
    hbdd.mono (Set.image_subset_range f _)
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_eptctr_dt_lower_bound hA hf1 hLip
  have hlim := eptctr_liminf_projGrad_eq_zero hA hf1 hLip hbdd_S
  have hsubseq := eptctr_exists_subseq_tendsto_projGrad_zero hA
    EptctrParams.isAdmissible_default hf1 hLip hbdd_S
  have htol : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      let xk := eptctrSeq f A b EptctrParams.default x₀ k
      let lamk := kktMultiplier f A xk
      ‖(projMatrix A).toEuclideanLin (gradient f xk)‖ ≤ ε ∧
        ‖(gradient (fun z ↦ linearLagrangianFn f A b z lamk) xk).ofLp‖ ≤ ε ∧
        ‖(A.toEuclideanLin xk - b).ofLp‖ = 0 ∧ ‖(A.toEuclideanLin xk - b).ofLp‖ ≤ ε :=
    fun ε hε ↦ eptctr_exists_step_linf_tol hA hf1 hLip hbdd_S hε
  exact ⟨⟨Lc, hLc, hLip⟩, ⟨δ, hδ_pos, fun k _ ↦ hδ k⟩, hlim, hsubseq, htol,
    htol ((1 : ℝ) / 10 ^ 6) (by positivity)⟩

/-- Table 1 convergence specification wrapper for any `C²`, globally lower-bounded objective `f`
with bounded constrained sublevel sets under a full-row-rank linear equality constraint `A x = b`
with `Fintype.card m < Fintype.card n`. -/
theorem table1_spec_of_sublevel_bounded
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (x₀ : EuclideanSpace ℝ n) (hA : A.rank = Fintype.card m)
    (hmn : Fintype.card m < Fintype.card n) (hf : ContDiff ℝ 2 f)
    (hbdd : BddBelow (Set.range f))
    (hsub : ∀ C : ℝ, Bornology.IsBounded {x | f x ≤ C ∧ x ∈ linearFeasibleSet A b}) :
    A.rank = Fintype.card m ∧ ‖projMatrix A‖ = 1 ∧
      (∃ δ > 0, ∀ k ≥ 1,
        EptctrParams.default.γ₂ * δ ≤ (eptctrIter f A b EptctrParams.default x₀ k).dt) ∧
      (Filter.liminf (fun k ↦ ‖(projMatrix A).toEuclideanLin
        (gradient f (eptctrSeq f A b EptctrParams.default x₀ k))‖) Filter.atTop = 0) ∧
      (∃ k : ℕ,
        let xk := eptctrSeq f A b EptctrParams.default x₀ k
        let lamk := kktMultiplier f A xk
        ‖(projMatrix A).toEuclideanLin (gradient f xk)‖ ≤ (1 : ℝ) / 10 ^ 6 ∧
          ‖(gradient (fun z ↦ linearLagrangianFn f A b z lamk) xk).ofLp‖ ≤ (1 : ℝ) / 10 ^ 6 ∧
          ‖(A.toEuclideanLin xk - b).ofLp‖ = 0 ∧
          ‖(A.toEuclideanLin xk - b).ofLp‖ ≤ (1 : ℝ) / 10 ^ 6) := by
  obtain ⟨_, hdt, hlim, _, _, htol⟩ :=
    eptctr_convergence_of_contDiff_two_of_sublevel_bounded x₀ hA hf hbdd hsub
  exact ⟨hA, l2_opNorm_projMatrix_eq_one hA hmn, hdt, hlim, htol⟩

end GeneralSmoothCoerciveBridge

/-! ### Unconditional Convergence and Termination on Appendix A Test Problems -/

section AppendixABenchmarks

/-! #### Benchmark Problem 1 (`n = 2 * d`, `m = d`) -/

/-- Because `example1Init d` is already feasible, `feasibleInit` leaves it unchanged. -/
theorem example1_feasibleInit_eq (d : ℕ) :
    feasibleInit (example1Mat d) (example1Rhs d) (example1Init d) = example1Init d :=
  (feasibleInit_eq_self_iff (example1Mat_rank d) (example1Rhs d) (example1Init d)).mpr
    (example1Init_mem_linearFeasibleSet d)

/-- Positive time-step lower bound along the Eptctr trajectory on Benchmark Problem 1 for every
dimension `d : ℕ`. -/
theorem example1_dt_lower_bound (d : ℕ) :
    ∃ δ > 0, ∀ k : ℕ,
      EptctrParams.default.γ₂ * δ ≤
        (eptctrIter (example1Obj d) (example1Mat d) (example1Rhs d)
          EptctrParams.default (example1Init d) k).dt :=
  dt_lower_bound_of_sublevel_bounded (example1Init d) (example1Mat_rank d)
    ((contDiff_example1Obj d).of_le le_top) (isBounded_sublevel_example1 d)

/-- Global convergence (`liminf ‖P ∇f(x_k)‖ = 0`) on Benchmark Problem 1 for every `d : ℕ`;
here `feasibleInit` equals `example1Init d` (`example1_feasibleInit_eq`). -/
theorem example1_liminf_projGrad_eq_zero (d : ℕ) :
    Filter.liminf (fun k ↦ ‖(projMatrix (example1Mat d)).toEuclideanLin
      (gradient (example1Obj d)
        (eptctrSeq (example1Obj d) (example1Mat d) (example1Rhs d)
          EptctrParams.default (example1Init d) k))‖) Filter.atTop = 0 :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example1Init d) (example1Mat_rank d)
    ((contDiff_example1Obj d).of_le le_top) (bddBelow_range_example1Obj d)
    (isBounded_sublevel_example1 d)).2.2.1

/-- Finite-step `ℓ^∞` KKT and feasibility stopping guarantee on Benchmark Problem 1 for every
`d : ℕ` and `ε > 0`. -/
theorem example1_exists_step_linf_tol (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      let xk := eptctrSeq (example1Obj d) (example1Mat d) (example1Rhs d)
        EptctrParams.default (example1Init d) k
      let lamk := kktMultiplier (example1Obj d) (example1Mat d) xk
      ‖(projMatrix (example1Mat d)).toEuclideanLin (gradient (example1Obj d) xk)‖ ≤ ε ∧
        ‖(gradient (fun z ↦ linearLagrangianFn (example1Obj d) (example1Mat d) (example1Rhs d)
          z lamk) xk).ofLp‖ ≤ ε ∧
        ‖((example1Mat d).toEuclideanLin xk - example1Rhs d).ofLp‖ = 0 ∧
        ‖((example1Mat d).toEuclideanLin xk - example1Rhs d).ofLp‖ ≤ ε :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example1Init d) (example1Mat_rank d)
    ((contDiff_example1Obj d).of_le le_top) (bddBelow_range_example1Obj d)
    (isBounded_sublevel_example1 d)).2.2.2.2.1 ε hε

/-! #### Benchmark Problem 2 (`n = 6 * d`, `m = 2 * d`) -/

/-- Positive time-step lower bound along the Eptctr trajectory on Benchmark Problem 2 for every
dimension `d : ℕ`. -/
theorem example2_dt_lower_bound (d : ℕ) :
    ∃ δ > 0, ∀ k : ℕ,
      EptctrParams.default.γ₂ * δ ≤
        (eptctrIter (example2Obj d) (example2Mat d) (example2Rhs d)
          EptctrParams.default (example2Init d) k).dt :=
  dt_lower_bound_of_sublevel_bounded (example2Init d) (example2Mat_rank d)
    ((contDiff_example2Obj d).of_le le_top) (isBounded_sublevel_example2 d)

/-- Global convergence (`liminf ‖P ∇f(x_k)‖ = 0`) on Benchmark Problem 2 for every `d : ℕ`. -/
theorem example2_liminf_projGrad_eq_zero (d : ℕ) :
    Filter.liminf (fun k ↦ ‖(projMatrix (example2Mat d)).toEuclideanLin
      (gradient (example2Obj d)
        (eptctrSeq (example2Obj d) (example2Mat d) (example2Rhs d)
          EptctrParams.default (example2Init d) k))‖) Filter.atTop = 0 :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example2Init d) (example2Mat_rank d)
    ((contDiff_example2Obj d).of_le le_top) (bddBelow_range_example2Obj d)
    (isBounded_sublevel_example2 d)).2.2.1

/-- Finite-step `ℓ^∞` KKT and feasibility stopping guarantee on Benchmark Problem 2 for every
`d : ℕ` and `ε > 0`. -/
theorem example2_exists_step_linf_tol (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      let xk := eptctrSeq (example2Obj d) (example2Mat d) (example2Rhs d)
        EptctrParams.default (example2Init d) k
      let lamk := kktMultiplier (example2Obj d) (example2Mat d) xk
      ‖(projMatrix (example2Mat d)).toEuclideanLin (gradient (example2Obj d) xk)‖ ≤ ε ∧
        ‖(gradient (fun z ↦ linearLagrangianFn (example2Obj d) (example2Mat d) (example2Rhs d)
          z lamk) xk).ofLp‖ ≤ ε ∧
        ‖((example2Mat d).toEuclideanLin xk - example2Rhs d).ofLp‖ = 0 ∧
        ‖((example2Mat d).toEuclideanLin xk - example2Rhs d).ofLp‖ ≤ ε :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example2Init d) (example2Mat_rank d)
    ((contDiff_example2Obj d).of_le le_top) (bddBelow_range_example2Obj d)
    (isBounded_sublevel_example2 d)).2.2.2.2.1 ε hε

/-! #### Benchmark Problem 3 (`n = 3 * d`, `m = 2 * d`) -/

/-- Positive time-step lower bound along the Eptctr trajectory on Benchmark Problem 3 for every
dimension `d : ℕ`. -/
theorem example3_dt_lower_bound (d : ℕ) :
    ∃ δ > 0, ∀ k : ℕ,
      EptctrParams.default.γ₂ * δ ≤
        (eptctrIter (example3Obj d) (example3Mat d) (example3Rhs d)
          EptctrParams.default (example3Init d) k).dt :=
  dt_lower_bound_of_sublevel_bounded (example3Init d) (example3Mat_rank d)
    ((contDiff_example3Obj d).of_le le_top) (isBounded_sublevel_example3 d)

/-- Global convergence (`liminf ‖P ∇f(x_k)‖ = 0`) on Benchmark Problem 3 for every `d : ℕ`. -/
theorem example3_liminf_projGrad_eq_zero (d : ℕ) :
    Filter.liminf (fun k ↦ ‖(projMatrix (example3Mat d)).toEuclideanLin
      (gradient (example3Obj d)
        (eptctrSeq (example3Obj d) (example3Mat d) (example3Rhs d)
          EptctrParams.default (example3Init d) k))‖) Filter.atTop = 0 :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example3Init d) (example3Mat_rank d)
    ((contDiff_example3Obj d).of_le le_top) (bddBelow_range_example3Obj d)
    (isBounded_sublevel_example3 d)).2.2.1

/-- Finite-step `ℓ^∞` KKT and feasibility stopping guarantee on Benchmark Problem 3 for every
`d : ℕ` and `ε > 0`. -/
theorem example3_exists_step_linf_tol (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      let xk := eptctrSeq (example3Obj d) (example3Mat d) (example3Rhs d)
        EptctrParams.default (example3Init d) k
      let lamk := kktMultiplier (example3Obj d) (example3Mat d) xk
      ‖(projMatrix (example3Mat d)).toEuclideanLin (gradient (example3Obj d) xk)‖ ≤ ε ∧
        ‖(gradient (fun z ↦ linearLagrangianFn (example3Obj d) (example3Mat d) (example3Rhs d)
          z lamk) xk).ofLp‖ ≤ ε ∧
        ‖((example3Mat d).toEuclideanLin xk - example3Rhs d).ofLp‖ = 0 ∧
        ‖((example3Mat d).toEuclideanLin xk - example3Rhs d).ofLp‖ ≤ ε :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example3Init d) (example3Mat_rank d)
    ((contDiff_example3Obj d).of_le le_top) (bddBelow_range_example3Obj d)
    (isBounded_sublevel_example3 d)).2.2.2.2.1 ε hε

/-! #### Benchmark Problem 4 (`n = 2 * d`, `m = d`) -/

/-- Positive time-step lower bound along the Eptctr trajectory on Benchmark Problem 4 for every
dimension `d : ℕ`. -/
theorem example4_dt_lower_bound (d : ℕ) :
    ∃ δ > 0, ∀ k : ℕ,
      EptctrParams.default.γ₂ * δ ≤
        (eptctrIter (example4Obj d) (example4Mat d) (example4Rhs d)
          EptctrParams.default (example4Init d) k).dt :=
  dt_lower_bound_of_sublevel_bounded (example4Init d) (example4Mat_rank d)
    ((contDiff_example4Obj d).of_le le_top) (isBounded_sublevel_example4 d)

/-- Global convergence (`liminf ‖P ∇f(x_k)‖ = 0`) on Benchmark Problem 4 for every `d : ℕ`. -/
theorem example4_liminf_projGrad_eq_zero (d : ℕ) :
    Filter.liminf (fun k ↦ ‖(projMatrix (example4Mat d)).toEuclideanLin
      (gradient (example4Obj d)
        (eptctrSeq (example4Obj d) (example4Mat d) (example4Rhs d)
          EptctrParams.default (example4Init d) k))‖) Filter.atTop = 0 :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example4Init d) (example4Mat_rank d)
    ((contDiff_example4Obj d).of_le le_top) (bddBelow_range_example4Obj d)
    (isBounded_sublevel_example4 d)).2.2.1

/-- Finite-step `ℓ^∞` KKT and feasibility stopping guarantee on Benchmark Problem 4 for every
`d : ℕ` and `ε > 0`. -/
theorem example4_exists_step_linf_tol (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      let xk := eptctrSeq (example4Obj d) (example4Mat d) (example4Rhs d)
        EptctrParams.default (example4Init d) k
      let lamk := kktMultiplier (example4Obj d) (example4Mat d) xk
      ‖(projMatrix (example4Mat d)).toEuclideanLin (gradient (example4Obj d) xk)‖ ≤ ε ∧
        ‖(gradient (fun z ↦ linearLagrangianFn (example4Obj d) (example4Mat d) (example4Rhs d)
          z lamk) xk).ofLp‖ ≤ ε ∧
        ‖((example4Mat d).toEuclideanLin xk - example4Rhs d).ofLp‖ = 0 ∧
        ‖((example4Mat d).toEuclideanLin xk - example4Rhs d).ofLp‖ ≤ ε :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example4Init d) (example4Mat_rank d)
    ((contDiff_example4Obj d).of_le le_top) (bddBelow_range_example4Obj d)
    (isBounded_sublevel_example4 d)).2.2.2.2.1 ε hε

/-! #### Benchmark Problem 5 (`n = 2 * d`, `m = d`) -/

/-- Because `example5Init d` is already feasible, `feasibleInit` leaves it unchanged. -/
theorem example5_feasibleInit_eq (d : ℕ) :
    feasibleInit (example5Mat d) (example5Rhs d) (example5Init d) = example5Init d :=
  (feasibleInit_eq_self_iff (example5Mat_rank d) (example5Rhs d) (example5Init d)).mpr
    (example5Init_mem_linearFeasibleSet d)

/-- Positive time-step lower bound along the Eptctr trajectory on Benchmark Problem 5 for every
dimension `d : ℕ`. -/
theorem example5_dt_lower_bound (d : ℕ) :
    ∃ δ > 0, ∀ k : ℕ,
      EptctrParams.default.γ₂ * δ ≤
        (eptctrIter (example5Obj d) (example5Mat d) (example5Rhs d)
          EptctrParams.default (example5Init d) k).dt :=
  dt_lower_bound_of_sublevel_bounded (example5Init d) (example5Mat_rank d)
    ((contDiff_example5Obj d).of_le le_top) (isBounded_sublevel_example5 d)

/-- Global convergence (`liminf ‖P ∇f(x_k)‖ = 0`) on Benchmark Problem 5 for every `d : ℕ`;
here `feasibleInit` equals `example5Init d` (`example5_feasibleInit_eq`). -/
theorem example5_liminf_projGrad_eq_zero (d : ℕ) :
    Filter.liminf (fun k ↦ ‖(projMatrix (example5Mat d)).toEuclideanLin
      (gradient (example5Obj d)
        (eptctrSeq (example5Obj d) (example5Mat d) (example5Rhs d)
          EptctrParams.default (example5Init d) k))‖) Filter.atTop = 0 :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example5Init d) (example5Mat_rank d)
    ((contDiff_example5Obj d).of_le le_top) (bddBelow_range_example5Obj d)
    (isBounded_sublevel_example5 d)).2.2.1

/-- Finite-step `ℓ^∞` KKT and feasibility stopping guarantee on Benchmark Problem 5 for every
`d : ℕ` and `ε > 0`. -/
theorem example5_exists_step_linf_tol (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      let xk := eptctrSeq (example5Obj d) (example5Mat d) (example5Rhs d)
        EptctrParams.default (example5Init d) k
      let lamk := kktMultiplier (example5Obj d) (example5Mat d) xk
      ‖(projMatrix (example5Mat d)).toEuclideanLin (gradient (example5Obj d) xk)‖ ≤ ε ∧
        ‖(gradient (fun z ↦ linearLagrangianFn (example5Obj d) (example5Mat d) (example5Rhs d)
          z lamk) xk).ofLp‖ ≤ ε ∧
        ‖((example5Mat d).toEuclideanLin xk - example5Rhs d).ofLp‖ = 0 ∧
        ‖((example5Mat d).toEuclideanLin xk - example5Rhs d).ofLp‖ ≤ ε :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example5Init d) (example5Mat_rank d)
    ((contDiff_example5Obj d).of_le le_top) (bddBelow_range_example5Obj d)
    (isBounded_sublevel_example5 d)).2.2.2.2.1 ε hε

/-! #### Benchmark Problem 6 (`n = 3 * d`, `m = 2 * d`) -/

/-- Positive time-step lower bound along the Eptctr trajectory on Benchmark Problem 6 for every
dimension `d : ℕ`. -/
theorem example6_dt_lower_bound (d : ℕ) :
    ∃ δ > 0, ∀ k : ℕ,
      EptctrParams.default.γ₂ * δ ≤
        (eptctrIter (example6Obj d) (example6Mat d) (example6Rhs d)
          EptctrParams.default (example6Init d) k).dt :=
  dt_lower_bound_of_sublevel_bounded (example6Init d) (example6Mat_rank d)
    ((contDiff_example6Obj d).of_le le_top) (isBounded_sublevel_example6 d)

/-- Global convergence (`liminf ‖P ∇f(x_k)‖ = 0`) on Benchmark Problem 6 for every `d : ℕ`. -/
theorem example6_liminf_projGrad_eq_zero (d : ℕ) :
    Filter.liminf (fun k ↦ ‖(projMatrix (example6Mat d)).toEuclideanLin
      (gradient (example6Obj d)
        (eptctrSeq (example6Obj d) (example6Mat d) (example6Rhs d)
          EptctrParams.default (example6Init d) k))‖) Filter.atTop = 0 :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example6Init d) (example6Mat_rank d)
    ((contDiff_example6Obj d).of_le le_top) (bddBelow_range_example6Obj d)
    (isBounded_sublevel_example6 d)).2.2.1

/-- Finite-step `ℓ^∞` KKT and feasibility stopping guarantee on Benchmark Problem 6 for every
`d : ℕ` and `ε > 0`. -/
theorem example6_exists_step_linf_tol (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      let xk := eptctrSeq (example6Obj d) (example6Mat d) (example6Rhs d)
        EptctrParams.default (example6Init d) k
      let lamk := kktMultiplier (example6Obj d) (example6Mat d) xk
      ‖(projMatrix (example6Mat d)).toEuclideanLin (gradient (example6Obj d) xk)‖ ≤ ε ∧
        ‖(gradient (fun z ↦ linearLagrangianFn (example6Obj d) (example6Mat d) (example6Rhs d)
          z lamk) xk).ofLp‖ ≤ ε ∧
        ‖((example6Mat d).toEuclideanLin xk - example6Rhs d).ofLp‖ = 0 ∧
        ‖((example6Mat d).toEuclideanLin xk - example6Rhs d).ofLp‖ ≤ ε :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example6Init d) (example6Mat_rank d)
    ((contDiff_example6Obj d).of_le le_top) (bddBelow_range_example6Obj d)
    (isBounded_sublevel_example6 d)).2.2.2.2.1 ε hε

/-! #### Benchmark Problem 7 (`n = 2 * d`, `m = d`) -/

/-- Positive time-step lower bound along the Eptctr trajectory on Benchmark Problem 7 for every
dimension `d : ℕ`. -/
theorem example7_dt_lower_bound (d : ℕ) :
    ∃ δ > 0, ∀ k : ℕ,
      EptctrParams.default.γ₂ * δ ≤
        (eptctrIter (example7Obj d) (example7Mat d) (example7Rhs d)
          EptctrParams.default (example7Init d) k).dt :=
  dt_lower_bound_of_sublevel_bounded (example7Init d) (example7Mat_rank d)
    ((contDiff_example7Obj d).of_le le_top) (isBounded_sublevel_example7 d)

/-- Global convergence (`liminf ‖P ∇f(x_k)‖ = 0`) on Benchmark Problem 7 for every `d : ℕ`. -/
theorem example7_liminf_projGrad_eq_zero (d : ℕ) :
    Filter.liminf (fun k ↦ ‖(projMatrix (example7Mat d)).toEuclideanLin
      (gradient (example7Obj d)
        (eptctrSeq (example7Obj d) (example7Mat d) (example7Rhs d)
          EptctrParams.default (example7Init d) k))‖) Filter.atTop = 0 :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example7Init d) (example7Mat_rank d)
    ((contDiff_example7Obj d).of_le le_top) (bddBelow_range_example7Obj d)
    (isBounded_sublevel_example7 d)).2.2.1

/-- Finite-step `ℓ^∞` KKT and feasibility stopping guarantee on Benchmark Problem 7 for every
`d : ℕ` and `ε > 0`. -/
theorem example7_exists_step_linf_tol (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      let xk := eptctrSeq (example7Obj d) (example7Mat d) (example7Rhs d)
        EptctrParams.default (example7Init d) k
      let lamk := kktMultiplier (example7Obj d) (example7Mat d) xk
      ‖(projMatrix (example7Mat d)).toEuclideanLin (gradient (example7Obj d) xk)‖ ≤ ε ∧
        ‖(gradient (fun z ↦ linearLagrangianFn (example7Obj d) (example7Mat d) (example7Rhs d)
          z lamk) xk).ofLp‖ ≤ ε ∧
        ‖((example7Mat d).toEuclideanLin xk - example7Rhs d).ofLp‖ = 0 ∧
        ‖((example7Mat d).toEuclideanLin xk - example7Rhs d).ofLp‖ ≤ ε :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example7Init d) (example7Mat_rank d)
    ((contDiff_example7Obj d).of_le le_top) (bddBelow_range_example7Obj d)
    (isBounded_sublevel_example7 d)).2.2.2.2.1 ε hε

/-! #### Benchmark Problem 8 (`n = 3 * d`, `m = d`) -/

/-- Positive time-step lower bound along the Eptctr trajectory on Benchmark Problem 8 for every
dimension `d : ℕ`. -/
theorem example8_dt_lower_bound (d : ℕ) :
    ∃ δ > 0, ∀ k : ℕ,
      EptctrParams.default.γ₂ * δ ≤
        (eptctrIter (example8Obj d) (example8Mat d) (example8Rhs d)
          EptctrParams.default (example8Init d) k).dt :=
  dt_lower_bound_of_sublevel_bounded (example8Init d) (example8Mat_rank d)
    ((contDiff_example8Obj d).of_le le_top) (isBounded_sublevel_example8 d)

/-- Global convergence (`liminf ‖P ∇f(x_k)‖ = 0`) on Benchmark Problem 8 for every `d : ℕ`. -/
theorem example8_liminf_projGrad_eq_zero (d : ℕ) :
    Filter.liminf (fun k ↦ ‖(projMatrix (example8Mat d)).toEuclideanLin
      (gradient (example8Obj d)
        (eptctrSeq (example8Obj d) (example8Mat d) (example8Rhs d)
          EptctrParams.default (example8Init d) k))‖) Filter.atTop = 0 :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example8Init d) (example8Mat_rank d)
    ((contDiff_example8Obj d).of_le le_top) (bddBelow_range_example8Obj d)
    (isBounded_sublevel_example8 d)).2.2.1

/-- Finite-step `ℓ^∞` KKT and feasibility stopping guarantee on Benchmark Problem 8 for every
`d : ℕ` and `ε > 0`. -/
theorem example8_exists_step_linf_tol (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      let xk := eptctrSeq (example8Obj d) (example8Mat d) (example8Rhs d)
        EptctrParams.default (example8Init d) k
      let lamk := kktMultiplier (example8Obj d) (example8Mat d) xk
      ‖(projMatrix (example8Mat d)).toEuclideanLin (gradient (example8Obj d) xk)‖ ≤ ε ∧
        ‖(gradient (fun z ↦ linearLagrangianFn (example8Obj d) (example8Mat d) (example8Rhs d)
          z lamk) xk).ofLp‖ ≤ ε ∧
        ‖((example8Mat d).toEuclideanLin xk - example8Rhs d).ofLp‖ = 0 ∧
        ‖((example8Mat d).toEuclideanLin xk - example8Rhs d).ofLp‖ ≤ ε :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example8Init d) (example8Mat_rank d)
    ((contDiff_example8Obj d).of_le le_top) (bddBelow_range_example8Obj d)
    (isBounded_sublevel_example8 d)).2.2.2.2.1 ε hε

/-! #### Benchmark Problem 9 (`n = 2 * d`, `m = d`) -/

/-- Because `example9Init d` is already feasible, `feasibleInit` leaves it unchanged. -/
theorem example9_feasibleInit_eq (d : ℕ) :
    feasibleInit (example9Mat d) (example9Rhs d) (example9Init d) = example9Init d :=
  (feasibleInit_eq_self_iff (example9Mat_rank d) (example9Rhs d) (example9Init d)).mpr
    (example9Init_mem_linearFeasibleSet d)

/-- Positive time-step lower bound along the Eptctr trajectory on Benchmark Problem 9 for every
dimension `d : ℕ`. -/
theorem example9_dt_lower_bound (d : ℕ) :
    ∃ δ > 0, ∀ k : ℕ,
      EptctrParams.default.γ₂ * δ ≤
        (eptctrIter (example9Obj d) (example9Mat d) (example9Rhs d)
          EptctrParams.default (example9Init d) k).dt :=
  dt_lower_bound_of_sublevel_bounded (example9Init d) (example9Mat_rank d)
    ((contDiff_example9Obj d).of_le le_top) (isBounded_sublevel_example9 d)

/-- Global convergence (`liminf ‖P ∇f(x_k)‖ = 0`) on Benchmark Problem 9 for every `d : ℕ`;
here `feasibleInit` equals `example9Init d` (`example9_feasibleInit_eq`). -/
theorem example9_liminf_projGrad_eq_zero (d : ℕ) :
    Filter.liminf (fun k ↦ ‖(projMatrix (example9Mat d)).toEuclideanLin
      (gradient (example9Obj d)
        (eptctrSeq (example9Obj d) (example9Mat d) (example9Rhs d)
          EptctrParams.default (example9Init d) k))‖) Filter.atTop = 0 :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example9Init d) (example9Mat_rank d)
    ((contDiff_example9Obj d).of_le le_top) (bddBelow_range_example9Obj d)
    (isBounded_sublevel_example9 d)).2.2.1

/-- Finite-step `ℓ^∞` KKT and feasibility stopping guarantee on Benchmark Problem 9 for every
`d : ℕ` and `ε > 0`. -/
theorem example9_exists_step_linf_tol (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      let xk := eptctrSeq (example9Obj d) (example9Mat d) (example9Rhs d)
        EptctrParams.default (example9Init d) k
      let lamk := kktMultiplier (example9Obj d) (example9Mat d) xk
      ‖(projMatrix (example9Mat d)).toEuclideanLin (gradient (example9Obj d) xk)‖ ≤ ε ∧
        ‖(gradient (fun z ↦ linearLagrangianFn (example9Obj d) (example9Mat d) (example9Rhs d)
          z lamk) xk).ofLp‖ ≤ ε ∧
        ‖((example9Mat d).toEuclideanLin xk - example9Rhs d).ofLp‖ = 0 ∧
        ‖((example9Mat d).toEuclideanLin xk - example9Rhs d).ofLp‖ ≤ ε :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example9Init d) (example9Mat_rank d)
    ((contDiff_example9Obj d).of_le le_top) (bddBelow_range_example9Obj d)
    (isBounded_sublevel_example9 d)).2.2.2.2.1 ε hε

/-! #### Benchmark Problem 10 (`n = 3 * d`, `m = d`) -/

/-- Because `example10Init d` is already feasible, `feasibleInit` leaves it unchanged. -/
theorem example10_feasibleInit_eq (d : ℕ) :
    feasibleInit (example10Mat d) (example10Rhs d) (example10Init d) = example10Init d :=
  (feasibleInit_eq_self_iff (example10Mat_rank d) (example10Rhs d) (example10Init d)).mpr
    (example10Init_mem_linearFeasibleSet d)

/-- Positive time-step lower bound along the Eptctr trajectory on Benchmark Problem 10 for every
dimension `d : ℕ`. -/
theorem example10_dt_lower_bound (d : ℕ) :
    ∃ δ > 0, ∀ k : ℕ,
      EptctrParams.default.γ₂ * δ ≤
        (eptctrIter (example10Obj d) (example10Mat d) (example10Rhs d)
          EptctrParams.default (example10Init d) k).dt :=
  dt_lower_bound_of_sublevel_bounded (example10Init d) (example10Mat_rank d)
    ((contDiff_example10Obj d).of_le le_top) (isBounded_sublevel_example10 d)

/-- Global convergence (`liminf ‖P ∇f(x_k)‖ = 0`) on Benchmark Problem 10 for every `d : ℕ`;
here `feasibleInit` equals `example10Init d` (`example10_feasibleInit_eq`). -/
theorem example10_liminf_projGrad_eq_zero (d : ℕ) :
    Filter.liminf (fun k ↦ ‖(projMatrix (example10Mat d)).toEuclideanLin
      (gradient (example10Obj d)
        (eptctrSeq (example10Obj d) (example10Mat d) (example10Rhs d)
          EptctrParams.default (example10Init d) k))‖) Filter.atTop = 0 :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example10Init d) (example10Mat_rank d)
    ((contDiff_example10Obj d).of_le le_top) (bddBelow_range_example10Obj d)
    (isBounded_sublevel_example10 d)).2.2.1

/-- Finite-step `ℓ^∞` KKT and feasibility stopping guarantee on Benchmark Problem 10 for every
`d : ℕ` and `ε > 0`. -/
theorem example10_exists_step_linf_tol (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      let xk := eptctrSeq (example10Obj d) (example10Mat d) (example10Rhs d)
        EptctrParams.default (example10Init d) k
      let lamk := kktMultiplier (example10Obj d) (example10Mat d) xk
      ‖(projMatrix (example10Mat d)).toEuclideanLin (gradient (example10Obj d) xk)‖ ≤ ε ∧
        ‖(gradient (fun z ↦ linearLagrangianFn (example10Obj d) (example10Mat d) (example10Rhs d)
          z lamk) xk).ofLp‖ ≤ ε ∧
        ‖((example10Mat d).toEuclideanLin xk - example10Rhs d).ofLp‖ = 0 ∧
        ‖((example10Mat d).toEuclideanLin xk - example10Rhs d).ofLp‖ ≤ ε :=
  (eptctr_convergence_of_contDiff_two_of_sublevel_bounded (example10Init d) (example10Mat_rank d)
    ((contDiff_example10Obj d).of_le le_top) (bddBelow_range_example10Obj d)
    (isBounded_sublevel_example10 d)).2.2.2.2.1 ε hε

end AppendixABenchmarks

end Papers.arxiv_2101_07055
